"""Run scripts/audit_lean.py on this repository's layout.

The gate is read unmodified and four substitutions are made in memory:
 1. path   `AutoMath/<mod>/X.lean` -> `<mod>/X.lean`
 2. names  `AutoMath.<mod>.name`   -> `<mod>.name`
 3. the unused-import test also covers `public import` lines (stricter than the original, which
    would silently skip every import of a file written with the module system);
 4. the lint command receives the lakefile option `weak.linter.style.header=false`, which the gate
    bypasses by calling `lean` directly (no licence has been chosen for this project).
Set S9_RAW_LINT=1 to leave out substitution 4.  All other checks, the forbidden patterns and the
axiom whitelist are the original ones.  Options are those of audit_lean.py."""
import os, pathlib, sys
src = pathlib.Path(__file__).resolve().parent.parent / "scripts" / "audit_lean.py"
code = src.read_text(encoding="utf-8")
lint = '"-D", "weak.linter.mathlibStandardSet=true",'
subs = [('"AutoMath" / mod_name', 'mod_name'), ("AutoMath.{mod_name}", "{mod_name}"),
        (r'r"^\s*import\s+\S+"', r'r"^\s*(?:public\s+)?import\s+\S+"')]
if not os.environ.get("S9_RAW_LINT"):
    subs.append((lint, lint + ' "-D", "weak.linter.style.header=false",'))
for old, new in subs:
    assert old in code, old
    code = code.replace(old, new)
exec(compile(code, str(src), "exec"), {"__name__": "__main__", "__file__": str(src)})
