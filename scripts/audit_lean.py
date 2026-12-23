#!/usr/bin/env python3
"""
Deterministic Zero-Trust Lean 4 Audit Gate (with Lean Lint & Article Hygiene Checks).

Modes:
  --mode statement : Pre-freeze mechanical check on Statement.lean:
                     1. Zero forbidden tokens in Statement.lean.
                     2. `lake build AutoMath.<mod>.Statement` passes.
                     3. Kernel check that `AutoMath.<mod>.TargetProp : Prop` and
                        `AutoMath.<mod>.hypotheses_nonvacuous` exist and compile.
                     4. `#print axioms` on `hypotheses_nonvacuous` uses ONLY standard axioms.
  --mode full      : Post-proof mechanical check on Statement.lean + Solution.lean (+ articles):
                     1. Statement.lean SHA256 matches frozen hash (prevents target tampering).
                     2. Zero forbidden tokens in both Statement.lean and Solution.lean.
                     3. `lake build` passes for both modules.
                     4. Kernel contract check via isolated Verify.lean:
                        - `_audit_contract_check : AutoMath.<mod>.TargetProp := AutoMath.<mod>.target_proof`
                        - `#print axioms` on BOTH `_audit_contract_check` AND `hypotheses_nonvacuous`
                          contains ONLY standard Lean axioms: {propext, Classical.choice, Quot.sound}.
                     5. Optional `lean4checker --fresh` replay if installed.
                     6. Lean cleanliness lint on Solution.lean:
                        - Captures compiler/linter warnings (unused variables, unused tactics, etc.).
                        - Mechanically detects unused imports (tests dropping each non-Statement import).
                     7. Article hygiene check on `articles/<mod>.md` and `articles/<mod>_zh.md` (if present):
                        - Flags internal telemetry/engineering strings (`audit_lean.py`, `SHA256`,
                          `first Lean iteration`, `TargetProp`, `hypotheses_nonvacuous`, etc.).
"""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
LEAN_MEMORY_MB = os.environ.get("AUTOMATH_LEAN_MEMORY_MB", "1536")
FORBIDDEN_PATTERNS = [
    r"\bsorry\b",
    r"\badmit\b",
    r"\baxiom\b",
    r"\bunsafe\b",
    r"\bimplemented_by\b",
    r"\bextern\b",
    r"\bnative_decide\b",
    r"\bpartial\b",
    r"\bsorryAx\b",
]

# Internal engineering/telemetry phrases forbidden inside mathematical articles
ARTICLE_BLACKLIST_PATTERNS = [
    (r"audit_lean\.py", "local audit script reference (`audit_lean.py`)"),
    (r"--mode\s+(?:full|statement)", "internal audit CLI flag (`--mode ...`)"),
    (r"\bSHA-?256\b", "internal hash/anti-cheat telemetry (`SHA256`)"),
    (r"first\s+Lean\s+iteration", "agent iteration telemetry (`first Lean iteration`)"),
    (r"首轮\s*Lean\s*形式化", "agent iteration telemetry (`首轮 Lean 形式化`)"),
    (r"\bTargetProp\b", "internal Lean contract identifier (`TargetProp`)"),
    (r"\bhypotheses_nonvacuous\b", "internal Lean witness identifier (`hypotheses_nonvacuous`)"),
    (r"\b(?:solution_loc|lines?\s+in\s+`?Solution\.lean`?|共\s*\d+\s*行)\b", "code line-count telemetry"),
]


def _ensure_tool_paths() -> None:
    extra = [
        Path.home() / ".elan" / "bin",
        Path.home() / ".local" / "bin",
    ]
    current = os.environ.get("PATH", "")
    parts = current.split(os.pathsep) if current else []
    for p in extra:
        if p.is_dir() and str(p) not in parts:
            parts.insert(0, str(p))
    os.environ["PATH"] = os.pathsep.join(parts)


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def strip_lean_comments(code: str) -> str:
    """Strip nested Lean block comments /- ... -/ and line comments -- ..."""
    out: list[str] = []
    i = 0
    n = len(code)
    depth = 0
    in_string = False
    while i < n:
        ch = code[i]
        nxt = code[i + 1] if i + 1 < n else ""
        if depth == 0:
            if in_string:
                out.append(ch)
                if ch == "\\" and i + 1 < n:
                    out.append(nxt)
                    i += 2
                    continue
                if ch == '"':
                    in_string = False
                i += 1
                continue
            if ch == '"':
                in_string = True
                out.append(ch)
                i += 1
                continue
            if ch == "/" and nxt == "-":
                depth = 1
                i += 2
                continue
            if ch == "-" and nxt == "-":
                while i < n and code[i] != "\n":
                    i += 1
                continue
            out.append(ch)
            i += 1
        else:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                i += 1
    return "".join(out)


def run_cmd(cmd: list[str], cwd: Path, timeout: int = 300) -> tuple[int, str, str]:
    resolved = shutil.which(cmd[0]) or cmd[0]
    p = subprocess.run(
        [resolved, *cmd[1:]],
        cwd=cwd,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=timeout,
    )
    return p.returncode, p.stdout, p.stderr


def parse_axioms_for(output: str, decl_name: str) -> tuple[set[str] | None, str | None]:
    """Parse `#print axioms <decl_name>` from Lean output."""
    escaped = re.escape(decl_name)
    if re.search(rf"'{escaped}'\s+does not depend on any axioms", output):
        return set(), None
    m = re.search(rf"'{escaped}'\s+depends on axioms:\s*\[([^\]]*)\]", output)
    if m:
        return {a.strip() for a in m.group(1).split(",") if a.strip()}, None
    return None, f"Could not parse #print axioms output for {decl_name}:\n{output[-1500:]}"


def scan_forbidden(label: str, fpath: Path) -> list[str]:
    errors = []
    cleaned = strip_lean_comments(fpath.read_text(encoding="utf-8"))
    for pat in FORBIDDEN_PATTERNS:
        if re.search(pat, cleaned):
            errors.append(f"Forbidden token matching {pat} found in {label}")
    return errors


def check_lean_lint(lean_root: Path, mod_name: str, sol_file: Path, check_imports: bool = True) -> list[str]:
    """
    Detect Lean compiler/linter warnings (unused variables, unused tactics, etc.)
    and mechanically test whether any non-Statement `import` in Solution.lean is unused.
    """
    warnings: list[str] = []

    # 1. Compile Solution.lean directly with standard mathlib linters enabled to capture all warnings
    rc, out, err = run_cmd(
        [
            "lake", "env", "lean",
            "-M", LEAN_MEMORY_MB,
            "-D", "linter.unusedVariables=true",
            "-D", "weak.linter.mathlibStandardSet=true",
            str(sol_file),
        ],
        cwd=lean_root,
        timeout=300,
    )
    combined = f"{out}\n{err}".strip()
    for ln in combined.splitlines():
        if ": warning:" in ln or ": warning(" in ln:
            warnings.append(f"Lean compiler warning: {ln.strip()}")

    # 2. Mechanical unused-import check: try removing each extra `import ...` one by one
    if check_imports:
        lines = sol_file.read_text(encoding="utf-8").splitlines(keepends=True)
        stmt_import = f"AutoMath.{mod_name}.Statement"
        import_indices = [
            (idx, ln.strip())
            for idx, ln in enumerate(lines)
            if re.match(r"^\s*import\s+\S+", ln) and stmt_import not in ln
        ]
        tmp_lint = lean_root / f".audit_lint_tmp_{mod_name}.lean"
        try:
            for idx, imp_line in import_indices:
                trial_lines = lines[:idx] + lines[idx + 1:]
                tmp_lint.write_text("".join(trial_lines), encoding="utf-8")
                trc, tout, terr = run_cmd(
                    ["lake", "env", "lean", "-M", LEAN_MEMORY_MB, str(tmp_lint)],
                    cwd=lean_root,
                    timeout=300,
                )
                if trc == 0:
                    warnings.append(f"Unused import in Solution.lean: `{imp_line}` (compiles cleanly without it)")
        finally:
            tmp_lint.unlink(missing_ok=True)

    return warnings


def check_article_hygiene(articles_dir: Path | None, mod_name: str) -> tuple[list[str], list[str]]:
    """Scan articles/<mod>.md and articles/<mod>_zh.md for forbidden pipeline/telemetry strings."""
    checked: list[str] = []
    warnings: list[str] = []
    if not articles_dir or not articles_dir.is_dir():
        return checked, warnings

    for fname in [f"{mod_name}.md", f"{mod_name}_zh.md"]:
        fpath = articles_dir / fname
        if not fpath.exists():
            continue
        checked.append(str(fpath))
        text = fpath.read_text(encoding="utf-8")
        for pat, desc in ARTICLE_BLACKLIST_PATTERNS:
            for m in re.finditer(pat, text, flags=re.IGNORECASE):
                line_no = text.count("\n", 0, m.start()) + 1
                warnings.append(f"{fname}:{line_no}: forbidden {desc} matched `{m.group(0)}`")
    return checked, warnings


def audit_statement(lean_root: Path, mod_name: str) -> dict:
    _ensure_tool_paths()
    lean_root = lean_root.resolve()
    report = {"mode": "statement", "passed": False, "errors": [], "axioms": []}
    stmt_file = lean_root / "AutoMath" / mod_name / "Statement.lean"
    if not stmt_file.exists():
        report["errors"].append("Missing Statement.lean")
        return report

    report["errors"].extend(scan_forbidden("Statement.lean", stmt_file))
    if report["errors"]:
        return report

    rc, out, err = run_cmd(
        ["lake", "build", f"AutoMath.{mod_name}.Statement"],
        cwd=lean_root,
        timeout=600,
    )
    if rc != 0:
        report["errors"].append(f"lake build Statement failed (rc={rc}):\n{out}\n{err}"[-2000:])
        return report

    verify_file = lean_root / f".audit_stmt_tmp_{mod_name}.lean"
    verify_code = (
        f"import AutoMath.{mod_name}.Statement\n\n"
        f"def _audit_target_prop_type : Prop := AutoMath.{mod_name}.TargetProp\n"
        f"#check @AutoMath.{mod_name}.hypotheses_nonvacuous\n"
        f"#print axioms AutoMath.{mod_name}.hypotheses_nonvacuous\n"
    )
    verify_file.write_text(verify_code, encoding="utf-8")
    try:
        rc, out, err = run_cmd(
            ["lake", "env", "lean", "-M", LEAN_MEMORY_MB, str(verify_file)],
            cwd=lean_root,
            timeout=300,
        )
        combined = f"{out}\n{err}".strip()
        if rc != 0:
            report["errors"].append(f"Statement contract/non-vacuity check failed:\n{combined}"[-2000:])
            return report

        axioms, perr = parse_axioms_for(combined, f"AutoMath.{mod_name}.hypotheses_nonvacuous")
        if perr or axioms is None:
            report["errors"].append(perr or "Unknown axiom parse error")
            return report
        report["axioms"] = sorted(axioms)
        illegal = axioms - ALLOWED_AXIOMS
        if illegal:
            report["errors"].append(f"Disallowed axioms in hypotheses_nonvacuous: {sorted(illegal)}")
            return report
    finally:
        verify_file.unlink(missing_ok=True)

    report["passed"] = True
    return report


def audit_full(
    lean_root: Path,
    mod_name: str,
    expected_stmt_hash: str,
    articles_dir: Path | None = None,
    check_imports: bool = True,
    strict_lint: bool = False,
    strict_hygiene: bool = True,
) -> dict:
    _ensure_tool_paths()
    lean_root = lean_root.resolve()
    if articles_dir is None:
        default_articles = lean_root.parent / "articles"
        if default_articles.is_dir():
            articles_dir = default_articles

    report = {
        "mode": "full",
        "passed": False,
        "errors": [],
        "axioms": [],
        "nonvacuous_axioms": [],
        "lint_warnings": [],
        "articles_checked": [],
        "article_hygiene_warnings": [],
    }
    stmt_file = lean_root / "AutoMath" / mod_name / "Statement.lean"
    sol_file = lean_root / "AutoMath" / mod_name / "Solution.lean"

    if not stmt_file.exists() or not sol_file.exists():
        report["errors"].append("Missing Statement.lean or Solution.lean")
        return report

    # 1. Frozen Statement Hash Check
    actual_hash = sha256_file(stmt_file)
    if actual_hash != expected_stmt_hash:
        report["errors"].append(
            f"TAMPERING DETECTED: Statement.lean hash mismatch ({actual_hash} != {expected_stmt_hash})"
        )
        return report

    # 2. Static Forbidden Token Scan on both files
    for label, fpath in [("Statement.lean", stmt_file), ("Solution.lean", sol_file)]:
        report["errors"].extend(scan_forbidden(label, fpath))

    if report["errors"]:
        return report

    # 3. Build Statement & Solution
    rc, out, err = run_cmd(
        ["lake", "build", f"AutoMath.{mod_name}.Statement", f"AutoMath.{mod_name}.Solution"],
        cwd=lean_root,
        timeout=600,
    )
    if rc != 0:
        report["errors"].append(f"lake build failed (rc={rc}):\n{out}\n{err}"[-2000:])
        return report

    # 4. Generate isolated Verify.lean & run kernel contract + axiom checks
    verify_file = lean_root / f".audit_verify_tmp_{mod_name}.lean"
    verify_code = (
        f"import AutoMath.{mod_name}.Statement\n"
        f"import AutoMath.{mod_name}.Solution\n\n"
        f"def _audit_contract_check : AutoMath.{mod_name}.TargetProp :=\n"
        f"  AutoMath.{mod_name}.target_proof\n\n"
        f"#print axioms _audit_contract_check\n"
        f"#print axioms AutoMath.{mod_name}.hypotheses_nonvacuous\n"
    )
    verify_file.write_text(verify_code, encoding="utf-8")

    try:
        rc, out, err = run_cmd(
            ["lake", "env", "lean", "-M", LEAN_MEMORY_MB, str(verify_file)],
            cwd=lean_root,
            timeout=300,
        )
        combined = f"{out}\n{err}".strip()
        if rc != 0:
            report["errors"].append(f"Kernel contract verification failed:\n{combined}"[-2000:])
            return report

        axioms, perr = parse_axioms_for(combined, "_audit_contract_check")
        if perr or axioms is None:
            report["errors"].append(perr or "Unknown axiom parse error")
            return report
        report["axioms"] = sorted(axioms)
        illegal = axioms - ALLOWED_AXIOMS
        if illegal:
            report["errors"].append(f"Disallowed axioms in target_proof: {sorted(illegal)}")
            return report

        nv_axioms, nv_err = parse_axioms_for(combined, f"AutoMath.{mod_name}.hypotheses_nonvacuous")
        if nv_err or nv_axioms is None:
            report["errors"].append(nv_err or "Missing hypotheses_nonvacuous")
            return report
        report["nonvacuous_axioms"] = sorted(nv_axioms)
        nv_illegal = nv_axioms - ALLOWED_AXIOMS
        if nv_illegal:
            report["errors"].append(f"Disallowed axioms in hypotheses_nonvacuous: {sorted(nv_illegal)}")
            return report
    finally:
        verify_file.unlink(missing_ok=True)

    # 5. Optional lean4checker fresh kernel replay
    if shutil.which("lean4checker"):
        rc, out, err = run_cmd(
            ["lake", "env", "lean4checker", "--fresh", f"AutoMath.{mod_name}.Solution"],
            cwd=lean_root,
            timeout=600,
        )
        if rc != 0:
            report["errors"].append(f"lean4checker replay failed:\n{out}\n{err}"[-2000:])
            return report

    # 6. Lean cleanliness lint (compiler warnings & unused imports)
    lint_warnings = check_lean_lint(lean_root, mod_name, sol_file, check_imports=check_imports)
    report["lint_warnings"] = lint_warnings
    if strict_lint and lint_warnings:
        report["errors"].extend(lint_warnings)

    # 7. Article hygiene check (if articles/<mod>.md or _zh.md exist)
    checked, art_warnings = check_article_hygiene(articles_dir, mod_name)
    report["articles_checked"] = checked
    report["article_hygiene_warnings"] = art_warnings
    if strict_hygiene and art_warnings:
        report["errors"].extend([f"Article hygiene violation: {w}" for w in art_warnings])

    report["passed"] = len(report["errors"]) == 0
    return report


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", choices=["full", "statement"], default="full")
    ap.add_argument("--lean-root", required=True)
    ap.add_argument("--mod-name", required=True)
    ap.add_argument("--stmt-hash", default="")
    ap.add_argument("--articles-dir", default="")
    ap.add_argument("--no-import-check", action="store_true")
    ap.add_argument("--strict-lint", action="store_true")
    ap.add_argument("--no-strict-hygiene", action="store_true")
    ap.add_argument("--out-json", required=True)
    args = ap.parse_args()

    if args.mode == "statement":
        res = audit_statement(Path(args.lean_root), args.mod_name)
    else:
        if not args.stmt_hash:
            print("ERROR: --stmt-hash is required in full mode", file=sys.stderr)
            sys.exit(2)
        art_dir = Path(args.articles_dir) if args.articles_dir else None
        res = audit_full(
            Path(args.lean_root),
            args.mod_name,
            args.stmt_hash,
            articles_dir=art_dir,
            check_imports=not args.no_import_check,
            strict_lint=args.strict_lint,
            strict_hygiene=not args.no_strict_hygiene,
        )

    out_path = Path(args.out_json)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(res, indent=2, ensure_ascii=False), encoding="utf-8")
    print(json.dumps(res, indent=2, ensure_ascii=False))
    sys.exit(0 if res["passed"] else 1)
