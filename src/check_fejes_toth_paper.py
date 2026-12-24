"""Consistency check of paper/fejes_toth_r3.tex and README.md against the Lean sources.

Only the standard library is used.  All table and identity checks are exact.
Options: --json FILE writes the results; --tex, --readme check other files (used by --self-test);
--self-test also runs the check on deliberately damaged copies and requires that each is rejected.
"""
import argparse, hashlib, json, math, pathlib, re, sys, tempfile
from fractions import Fraction as Q

ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN = ROOT / "FejesToth"
SHA = "801d472f0503c4864df8b64994564d61e3b09527c50f8bf65e102b6584e2f3e9"
FORBIDDEN = [r"\bAI\b", r"\bLLMs?\b", r"\bGPT", r"\bclaude\b", r"\bgemini\b", r"\banthropic\b", r"\bopenai\b",
    r"\bcopilot\b", r"\bchatbots?\b", r"language models?\b", r"artificial intelligence", r"machine learning",
    r"neural", r"\bagents?\b", r"\bagentic\b", r"\bprompts?\b", r"\bpipelines?\b", r"\bbenchmarks?\b",
    r"\bduet\b", r"\breferee\b", r"\bhostile\b", r"\bsprint\b", r"\bautomath\b(?!_LEAN_MEMORY_MB)",
    r"groundbreaking", r"breakthrough", r"revolutionary", r"unprecedented", r"remarkabl[ey]", r"stunning",
    r"spectacular", r"state[- ]of[- ]the[- ]art", r"game[- ]chang", r"world[- ]first", r"first[- ]ever",
    r"\bamazing", r"\bincredibl", r"\bextraordinar", r"\bastonish", r"\bmonumental", r"\bseminal",
    r"\bhistoric\b", r"\bcutting[- ]edge", r"\bparadigm"]


class Report:
    def __init__(self):
        self.items = []

    def __call__(self, name, ok, detail=""):
        self.items.append({"check": name, "ok": bool(ok), "detail": str(detail)})

    @property
    def failures(self):
        return [i for i in self.items if not i["ok"]]


def read(p):
    return pathlib.Path(p).read_text(encoding="utf-8")


def strip_tex_comments(t):
    return re.sub(r"(?<!\\)%.*", "", t)


# ---------------------------------------------------------------- Lean side

def lean_rows(name):
    body = read(LEAN / "Kernel.lean").split("def " + name)[1].split("\n\n")[0]
    return {(int(i), int(j)): [int(x) for x in r.split(",")]
            for i, j, r in re.findall(r"\| (\d), (\d) => \[([^\]]*)\]", body)}


def lean_index():
    """Modules (dotted, without the FejesToth prefix) and declared names (last components)."""
    mods, decls = set(), set()
    for f in LEAN.rglob("*.lean"):
        rel = f.relative_to(LEAN).with_suffix("")
        mods.add(".".join(rel.parts))
        if rel.parts[0] == "Certs" and rel.parts[1] != "Cover":
            continue
        t = read(f)
        decls |= set(re.findall(r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|public)\s+)*"
                                r"(?:theorem|lemma|def|abbrev|structure|inductive)\s+([^\s:({\[]+)", t, re.M))
    return mods, decls


def decode_certificates():
    """Leaves per region and per kind, and subtrees per region, read from the encoded trees."""
    leaves, kinds, subs, bad = {}, [0] * 4, {}, 0
    pat = re.compile(r"theorem r(\d+)_\d+ : Cov \(leaf (true|false).*?\.run 40 (0x[0-9a-f]+) 1 _ _ _ "
                     r"\(by decide \+kernel\)", re.S)
    size = {0: 3, 1: 115, 2: 136, 3: 115}
    for f in sorted((LEAN / "Certs").glob("Shard*.lean")):
        for reg, lam, hexa in pat.findall(read(f)):
            reg, K, lam = int(reg), int(hexa, 16), lam == "true"
            # Work on a little-endian byte string: slicing a huge integer repeatedly is slow.
            by = K.to_bytes((K.bit_length() + 7) // 8 + 32, "little")
            p, todo, n = 1, 1, 0
            while todo:
                code = int.from_bytes(by[p >> 3:(p >> 3) + 18], "little") >> (p & 7)
                todo -= 1
                kind = code % 8
                if kind < 4:
                    kinds[kind] += 1; n += 1; p += size[kind]
                else:
                    axis, z = code // 8 % 4, code // 32 % 8192
                    p += 18; todo += 2 + (z % 1024 == 0 and not (axis == 0 and lam))
            bad += p < K.bit_length()  # the walk must consume every bit; leading zeros are not stored
            leaves[reg] = leaves.get(reg, 0) + n
            subs[reg] = subs.get(reg, 0) + 1
    return leaves, subs, kinds, bad


# ---------------------------------------------------------------- the kernel, exactly

def make_cell(V, C, R):
    g = lambda T, i, j: T[min(i, j), max(i, j)]

    def lin(T, d):
        k = min(7, math.floor(d)); w = d - k
        return (1 - w) * T[k] + w * T[k + 1]

    br = lambda p, q: min(p, q) - p * q

    def cell(a, b, d):
        """6000/pi times the kernel."""
        i, j = min(3, math.floor(a)), min(3, math.floor(b)); u, v = a - i, b - j
        r = sum(x * y * lin(g(V, i + s, j + t), d) for s, x in ((0, 1 - u), (1, u)) for t, y in ((0, 1 - v), (1, v)))
        p, q = (u if i <= 1 else 1 - u), (v if j <= 1 else 1 - v)
        li, lj = (i if i <= 1 else 3 - i), (j if j <= 1 else 3 - j)
        sg = 1 if (i <= 1) == (j <= 1) else -1
        e = d if sg == 1 else 8 - d
        return r + Q(sg, 4) * (br(p, q) * lin(g(C, li, lj), e) + br(p, 1 - q) * lin(g(R, li, lj), e))
    return cell


def check_math(rep, V, C, R):
    cell = make_cell(V, C, R)
    tau = lambda x: Q(2, 125) * (-x if x <= 1 else x - 2 if x <= 3 else 4 - x)
    fold = lambda s: min(s, 8 - s)
    # four unisolvent points for span{1, u, v, uv} in each of the four triangles of a unit square
    base = [(Q(0), Q(0)), (Q(1), Q(0)), (Q(1, 2), Q(1, 2)), (Q(1, 2), Q(1, 4))]
    turn = lambda u, v: (1 - v, u)
    tri = [base]
    for _ in range(3):
        tri.append([turn(*p) for p in tri[-1]])
    pts = [(i + u, j + v) for i in range(4) for j in range(4) for t in tri for u, v in t]
    third = Q(1, 3)
    i1 = all(cell(a, b, Q(0)) == 6000 * (third - abs(a - b) / 8 - (tau(a) + tau(b)) / 2 + tau(abs(a - b))) for a, b in pts)
    i2 = all(cell(a, b, Q(8)) == 6000 * (third - fold(a + b) / 8 - (tau(a) + tau(b)) / 2 + tau(fold(a + b))) for a, b in pts)
    i3 = all(cell(Q(4), Q(4), Q(d)) == 6000 * (third - Q(fold(d), 8) - 2 * tau(fold(d))) for d in range(9))
    i4 = all(cell(Q(0), Q(b), Q(d)) == 6000 * (third - Q(b, 8) + tau(Q(b)) / 2) for b in range(5) for d in range(9))
    i5 = all(cell(Q(4), Q(b), Q(4)) == 6000 * (-Q(1, 6) + tau(Q(b))) for b in range(5))
    for n, ok in zip(("I1", "I2", "I3", "I4", "I5"), (i1, i2, i3, i4, i5)):
        rep(f"identity ({n}) holds exactly", ok)
    g = lambda T, i, j, k: T[min(i, j), max(i, j)][min(k % 16, 16 - k % 16)]
    rep("rank relation for V", all(g(V, 4 - i, j, k + 8) + g(V, i, j, k) + g(V, 4, j, k + 4) == 0
                                   for i in range(5) for j in range(5) for k in range(16)))
    rep("rows V0j constant, rows V4j symmetric", all(len(set(V[0, j])) == 1 for j in range(5)) and
        all(V[j, 4] == V[j, 4][::-1] for j in range(5)))
    # frame and cluster formulas (polynomials of degree <= 1 in each variable on each half)
    gg = lambda W, U: 558 - 140 * (W + U) + Q(351, 2) * W * U + 333 * min(W, U)
    gs = lambda W, U: 558 - 140 * (W + U) + 24 * W * U - 213 * min(W, U)
    ok = True
    for W, U in ((Q(1, 5), Q(1, 7)), (Q(1, 7), Q(1, 5)), (Q(0), Q(1, 3)), (Q(1, 3), Q(0)), (Q(1, 2), Q(1, 2)), (Q(0), Q(0))):
        for N in (Q(0), Q(1, 3), Q(1)):
            k0 = -1000 + 96 * (W + U) + 46 * W * U
            ok &= cell(4 - W, 4 - U, 4 - N) == k0 + N * gg(W, U) and cell(4 - W, 4 - U, 4 + N) == k0 + N * gs(W, U)
    rep("cell formulas near the frame", ok)
    ok = True
    for S, W, U, X, N, M in ((Q(1, 5), Q(1, 7), Q(1, 11), Q(1, 3), Q(1, 4), Q(1, 6)), (Q(1, 9), Q(2, 5), Q(1, 4), Q(1, 8), Q(2, 3), Q(1, 5)),
                             (Q(1, 3), Q(1, 2), Q(2, 5), Q(3, 4), Q(1, 7), Q(5, 6)), (Q(2, 5), Q(1, 3), Q(0), Q(1, 2), Q(1), Q(0))):
        F = lambda A, B, Cc: 6000 - 750 * (S + 8 - W - U) - cell(4 - W, 4 - U, A) - cell(S, 4 - U, B) - cell(S, 4 - W, Cc)
        head = 846 * (W - U) + 558 * (X - S) + X * (Q(67, 2) * U - 140 * (W - U) - 133 * U * W) + 46 * S * (U + W) - 140 * S * (N + M)
        tail = 24 * S * U * M - 213 * min(S, U) * M
        ok &= F(X, 4 - M, 4 - N) == head + 24 * S * W * N - 213 * min(S, W) * N + tail
        ok &= F(X, 4 - M, 4 + N) == head + Q(351, 2) * S * W * N + 333 * min(S, W) * N + tail
        ok &= F(8 - X, 4 + M, 4 + N) == (846 * (W + U) + 558 * (X - S) - 140 * X * (U + W) - 76 * X * U * W + 46 * S * (U + W)
              - 140 * S * (N + M) + 102 * X * min(W, U) + Q(351, 2) * S * (W * N + U * M) + 333 * (min(S, W) * N + min(S, U) * M))
    rep("deficit formulas near a short side", ok)


def fourier_blocks(V, C, R):
    hat = lambda T, m: sum(T[min(k, 16 - k)] * math.cos(m * k * math.pi / 8) for k in range(16))
    P = {k: [a + b for a, b in zip(C[k], R[k])] for k in C}
    M = {k: [a - b for a, b in zip(C[k], R[k])] for k in C}
    rows = []
    for m in range(9):
        p, q = (1, 4) if m % 2 == 0 else (1, 2)
        rows.append([hat(V[p, p], m), hat(V[p, q], m), hat(V[q, q], m)] + [hat(T[k], m) for T in (P, M) for k in ((0, 0), (0, 1), (1, 1))])
    return rows


# ---------------------------------------------------------------- the text side

NUM = re.compile(r"^\$(-?\d+(?:\.\d+)?)\$$")


def tex_rows(tex):
    """All table rows as lists of stripped cells."""
    out = []
    for body in re.findall(r"\\begin\{tabular\}.*?\\end\{tabular\}", tex, re.S):
        for line in body.split("\n"):
            if "&" in line and line.rstrip().endswith("\\\\"):
                out.append([c.strip() for c in line.rstrip()[:-2].split("&")])
    return out


def check_tables(rep, tex, V, C, R):
    rows, seen, wrong, n = tex_rows(tex), {}, [], 0
    for r in rows:
        m = re.match(r"^\$([VCR])_\{(\d)(\d)\}\$$", r[0])
        if m:
            key = (m[1], int(m[2]), int(m[3]))
            if key in seen:
                wrong.append(f"duplicate {key}")
            vals = [NUM.match(c) for c in r[1:]]
            seen[key] = [int(v[1]) if v and "." not in v[1] else None for v in vals]
    for name, T in (("V", V), ("C", C), ("R", R)):
        for (i, j), want in T.items():
            got = seen.pop((name, i, j), None)
            n += len(want)
            if got != want:
                wrong.append(f"{name}{i}{j}: tex {got}, Lean {want}")
    wrong += [f"extra row {k}" for k in seen]
    rep(f"V, C, R tables agree with Kernel.lean ({n} integers)", not wrong and n == 189, wrong[:3])
    blk, bad = fourier_blocks(V, C, R), []
    got = [r for r in rows if len(r) == 10 and re.match(r"^\$\d\$$", r[0])]
    for r in got:
        m = int(r[0].strip("$"))
        for x, c in zip(blk[m], r[1:]):
            v = NUM.match(c)
            if not v or abs(float(v[1]) - x) > 0.00501:
                bad.append((m, c, x))
        s = [float(NUM.match(c)[1]) for c in r[1:]] if not bad else []
        for k in range(0, len(s), 3):
            a, b, d = s[k:k + 3]
            slack = 0.0051 * (abs(a) + 2 * abs(b) + abs(d)) + 1e-3
            if not (a > 0.01 and (a * d - b * b > slack or (k == 0 and m in (4, 8) and b == d == 0))):
                bad.append((m, k, "not positive"))
    rep("table of the 27 blocks: values and positivity", len(got) == 9 and not bad, bad[:3])


def check_certificate_numbers(rep, tex, readme, cert):
    leaves, subs, kinds, bad = cert
    rep("every encoded tree is decoded to its last bit", bad == 0, bad)
    rows = {}
    for r in tex_rows(tex):
        if len(r) == 8 and re.match(r"^\$\d\$$", r[0]):
            rows[int(r[0].strip("$"))] = (int(r[6].strip("$")), int(r[7].strip("$")))
    want = {k: (subs[k], leaves[k]) for k in leaves}
    rep(f"region table agrees with the {len(want)} regions in Certs", rows == want, "" if rows == want else (rows, want))
    regions = set(map(int, re.findall(r"theorem region(\d+)", read(LEAN / "Certs" / "Cover.lean"))))
    rep("regions declared in Certs.Cover", regions == set(leaves), sorted(regions))
    flat = tex.replace("$", "")
    for n, what in [(sum(leaves.values()), "leaves"), (sum(subs.values()), "subtrees")]:
        for label, t in (("paper", flat), ("README", readme)):
            said = [int(x) for x in re.findall(rf"\b(\d{{3,}})\s+{what}", t)]
            rep(f"number of {what} ({n}) in the {label}", said and set(said) <= {n} | (set(kinds) if what == "leaves" else set()), said)
    for k, n in enumerate(kinds):
        rep(f"number of leaves of kind {k} ({n}) in the paper", re.search(rf"\({k}\).*?There are {n} such leaves", flat, re.S))
    files = sum(1 for _ in LEAN.rglob("*.lean"))
    ok = all(re.search(rf"\b{x}\b", t) for t in (flat, readme) for x in (files, files + 1))
    rep(f"module counts {files} and {files + 1}", ok and len(list((LEAN / "Certs").glob("Shard*.lean"))) == 60)


EXTERNAL = {"sorry", "native_decide", "decide +kernel", "#print axioms", "propext", "Classical.choice", "Quot.sound",
            "leanchecker", "FejesToth", "lake build FejesToth", "leanchecker FejesToth"}


def check_names(rep, tex, readme, mods, decls):
    names = re.findall(r"\\lean\{([^}]*)\}", tex.split("\\begin{document}")[-1])
    known = lambda n: n in mods or n in decls or n in EXTERNAL or n.removeprefix("FejesToth.") in mods | decls
    rep(f"Lean names in the paper exist ({len(set(names))} distinct)", names and all(map(known, names)), sorted({n for n in names if not known(n)}))
    code = re.sub(r"```.*?```", "", readme, flags=re.S)
    ticks = [t for t in re.findall(r"`([^`\n]+)`", code)]
    bad = []
    for t in ticks:
        if re.fullmatch(r"[A-Za-z0-9_./*-]+\.(lean|py|tex)|[A-Za-z]+(/[A-Za-z]+)*/", t):
            cand = [ROOT, LEAN]
            if not any((list(c.glob(t)) if "*" in t else (c / t).exists()) for c in cand):
                bad.append(t)
        elif re.fullmatch(r"[A-Za-z]\w*_\w+|[A-Z][a-z]+\w*[A-Z0-9]\w*|target\w+", t) and not known(t):
            if not (re.fullmatch(r"Shard\d\d", t) and f"Certs.{t}" in mods):
                bad.append(t)
    rep(f"files and Lean names in the README exist ({len(set(ticks))} code spans)", not bad, bad)
    for m in re.findall(r"^\| [^|]* \| `(\w+)` \| `FejesToth/(\w+)\.lean` \|", readme, re.M):
        rep(f"README: {m[0]} is declared in {m[1]}.lean", re.search(rf"^(?:theorem|lemma) {m[0]}\b", read(LEAN / f"{m[1]}.lean"), re.M))
    used = {n for n in names if n in mods}
    missing = {m for m in mods if m not in used and not re.fullmatch(r"Certs\.Shard\d\d|SinTable\.Part\d", m)}
    rep("file map of the paper lists every module", not missing, sorted(missing))
    for label, txt in (("paper", tex), ("README", readme)):
        targets = set(re.findall(r"(?:lake build|leanchecker) FejesToth\.([\w.]+)", txt)) - {"Certs.Shard"}
        rep(f"build targets in the {label} exist", targets and targets <= mods, sorted(targets - mods))
    paths = re.findall(r"\\file\{([^}]*)\}", tex) + re.findall(r"\bworkspace/[\w./]+|\bsrc/[\w./]+\.py", tex + readme)
    bad = [p for p in paths if ("/" in p or p.endswith(".lean")) and not p.startswith("leanprover/") and not (ROOT / p).exists()]
    rep("paths in paper and README exist", not bad, bad)


def check_latex(rep, raw):
    tex = strip_tex_comments(raw)
    body = re.sub(r"\\begin\{verbatim\}.*?\\end\{verbatim\}", "", tex, flags=re.S)
    depth = low = 0
    for ch in re.sub(r"\\[{}\\]", "", body):
        depth += (ch == "{") - (ch == "}"); low = min(low, depth)
    rep("braces balanced", depth == 0 and low == 0, (depth, low))
    stack, err = [], []
    for m in re.finditer(r"\\(begin|end)\{([^}]*)\}", tex):
        if m[1] == "begin":
            stack.append(m[2])
        elif not stack or stack.pop() != m[2]:
            err.append(m[0]); break
    rep("environments balanced", not stack and not err, (stack, err))
    clean = re.sub(r"\\(?:lean|file|url)\{[^}]*\}", "", body)
    clean = re.sub(r"\\\\(?:\[[^\]]*\])?", " ", clean)
    paras = re.split(r"\n\s*\n", clean)
    rep("dollar signs paired in every paragraph", all(len(re.findall(r"(?<!\\)\$", p)) % 2 == 0 for p in paras),
        [p[:60] for p in paras if len(re.findall(r"(?<!\\)\$", p)) % 2][:3])
    rep("display brackets balanced", len(re.findall(r"\\\[", clean)) == len(re.findall(r"\\\]", clean)))
    rep("\\left and \\right balanced", len(re.findall(r"\\left\b", body)) == len(re.findall(r"\\right\b", body)))
    # subscripts and superscripts only in math mode
    txt = re.sub(r"\\begin\{(equation|align|align\*|multline|multline\*)\}.*?\\end\{\1\}", "", clean, flags=re.S)
    txt = re.sub(r"\\\[.*?\\\]", "", txt, flags=re.S); txt = re.sub(r"(?<!\\)\$.*?(?<!\\)\$", "", txt, flags=re.S)
    txt = re.sub(r"\\(?:label|ref|eqref|cite|bibitem|newcommand|begin|end)\*?\{[^}]*\}", "", txt.split("\\begin{document}")[-1])
    rep("no _ or ^ outside math mode", not re.search(r"(?<!\\)[_^]", txt), re.findall(r".{0,30}(?<!\\)[_^].{0,20}", txt)[:3])
    labels = re.findall(r"\\label\{([^}]*)\}", tex)
    refs = {r for g in re.findall(r"\\(?:eq|page)?ref\{([^}]*)\}", tex) for r in g.split(",")}
    rep("labels unique", len(labels) == len(set(labels)), [x for x in labels if labels.count(x) > 1])
    rep(f"no undefined references ({len(refs)} used)", refs <= set(labels), sorted(refs - set(labels)))
    items = re.findall(r"\\bibitem\{([^}]*)\}", tex)
    cites = {c.strip() for g in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]*)\}", tex) for c in g.split(",")}
    rep(f"no undefined citations ({len(cites)} used)", cites <= set(items) and len(items) == len(set(items)), sorted(cites - set(items)))
    rep("every bibliography entry is cited", set(items) <= cites, sorted(set(items) - cites))
    # every control sequence is either defined here or in the list of standard commands
    pre = set(re.findall(r"\\(?:newcommand|DeclareUrlCommand)\{?\\([A-Za-z]+)", tex))
    std = set("""documentclass usepackage DeclareUrlCommand urlstyle newtheorem theoremstyle numberwithin newcommand title author
    subjclass keywords begin end maketitle section subsection label ref eqref cite bibitem caption small footnotesize toprule midrule
    bottomrule multicolumn setlength tabcolsep item emph textbf texttt url qed noindent medskip tag notag displaystyle text mathbb
    mathcal mathbf mathrm mathsf operatorname langle rangle lvert rvert lVert rVert lfloor rfloor lambda Lambda rho beta ell varepsilon
    delta theta mu nu pi sigma Sigma varphi psi chi tau alpha gamma eta angle frac tfrac sum int iint iiint min max cos sin tan arccos
    le ge ne in to infty cdot times dots quad qquad bigl bigr Bigl Bigr left right bar widehat perp mid subset cup cap mapsto
    downarrow equiv notin not i R Z S pm partial operatorname textwidth dd""".split())
    used = set(re.findall(r"\\([A-Za-z]+)", body)) | {"R"}
    rep("control sequences known", used <= std | pre, sorted(used - std - pre))
    rep("document is complete", all(x in tex for x in ("\\begin{abstract}", "\\maketitle", "\\begin{thebibliography}", "\\end{document}")))
    # rows of every tabular have as many cells as the column specification
    bad = []
    for spec, b in re.findall(r"\\begin\{tabular\}\{((?:[^{}]|\{(?:[^{}]|\{[^{}]*\})*\})*)\}(.*?)\\end\{tabular\}", tex, re.S):
        s = re.sub(r"\*\{(\d+)\}\{(\w)\}", lambda m: m[2] * int(m[1]), spec); s = re.sub(r"p\{[^}]*\}", "p", s)
        for line in b.split("\n"):
            if line.rstrip().endswith("\\\\"):
                k = line.replace("\\&", "").count("&") + 1 + sum(int(x) - 1 for x in re.findall(r"\\multicolumn\{(\d+)\}", line))
                if k != len(s):
                    bad.append((s, line[:50]))
    rep("table rows match their column specifications", not bad, bad[:3])


def check_text(rep, name, t):
    hits = [m[0] for p in FORBIDDEN for m in re.finditer(p, t, re.I)]
    rep(f"{name}: no forbidden words", not hits, hits)
    rep(f"{name}: ASCII only", t.isascii(), [c for c in t if ord(c) > 127][:5])
    rep(f"{name}: statement hash", SHA in t and all(h == SHA for h in re.findall(r"\b[0-9a-f]{64}\b", t)))
    rep(f"{name}: no e-mail address or local path", not re.search(r"[\w.]+@[\w.]+\.\w+|[CD]:\\", t))


def run(tex_path, readme_path, shared):
    rep = Report()
    raw, readme = read(tex_path), read(readme_path)
    tex = strip_tex_comments(raw)
    V, C, R, mods, decls, cert = shared
    rep("SHA256 of FejesToth/Statement.lean", hashlib.sha256((LEAN / "Statement.lean").read_bytes()).hexdigest() == SHA)
    check_math(rep, V, C, R)
    check_tables(rep, tex, V, C, R)
    check_certificate_numbers(rep, tex, readme, cert)
    check_names(rep, tex, readme, mods, decls)
    check_latex(rep, raw)
    check_text(rep, "paper", raw)
    check_text(rep, "README", readme)
    tool = read(ROOT / "lean-toolchain").strip()
    rep("toolchain", tool in raw and tool in readme, tool)
    return rep


DAMAGE = [("table entry", "tex", "$-641$", "$-614$"), ("table sign", "tex", "$V_{03}$ & $-202$", "$V_{03}$ & $202$"),
    ("C entry", "tex", "$5514$", "$5541$"), ("block entry", "tex", "$14200.00$", "$14201.00$"),
    ("theorem name", "tex", r"\lean{kernel_psd}", r"\lean{kernel_psd_strong}"), ("module name", "tex", r"\lean{CertLoops}", r"\lean{CertLoop}"),
    ("leaf count", "tex", "$39249$", "$39339$"), ("region row", "tex", "$13381$", "$13380$"), ("reference", "tex", r"\ref{lem:frame}", r"\ref{lem:frames}"),
    ("citation", "tex", r"\cite{Lean4}", r"\cite{Lean5}"), ("brace", "tex", r"\begin{abstract}", r"\begin{abstract}{"),
    ("environment", "tex", r"\end{corollary}", ""), ("hash", "tex", SHA, SHA[:-1] + "8"), ("hash", "readme", SHA, SHA[:-1] + "8"),
    ("forbidden word", "tex", "\\maketitle", "\\maketitle A breakthrough."), ("theorem name", "readme", "`target_proof`", "`target_prof`"),
    ("file name", "readme", "`FejesToth/Dim2.lean`", "`FejesToth/Dim3.lean`"), ("math mode", "tex", "$39249$", "$39249")]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--tex", default=ROOT / "paper" / "fejes_toth_r3.tex")
    ap.add_argument("--readme", default=ROOT / "README.md")
    ap.add_argument("--json")
    ap.add_argument("--self-test", action="store_true")
    a = ap.parse_args()
    shared = (lean_rows("vRow"), lean_rows("cRow"), lean_rows("rRow"), *lean_index(), decode_certificates())
    rep = run(a.tex, a.readme, shared)
    for i in rep.items:
        print(("PASS  " if i["ok"] else "FAIL  ") + i["check"] + ("" if i["ok"] else "   " + i["detail"]))
    controls = []
    if a.self_test:
        with tempfile.TemporaryDirectory() as d:
            for name, which, old, new in DAMAGE:
                src = {"tex": read(a.tex), "readme": read(a.readme)}
                applied = old in src[which]
                src[which] = src[which].replace(old, new, 1)
                for k, v in src.items():
                    (pathlib.Path(d) / k).write_text(v, encoding="utf-8", newline="\n")
                bad = run(pathlib.Path(d) / "tex", pathlib.Path(d) / "readme", shared).failures
                new_bad = [b["check"] for b in bad if b["check"] not in {f["check"] for f in rep.failures}]
                controls.append({"damage": f"{name} ({which})", "detected": applied and bool(new_bad), "by": new_bad})
                print(("DETECTED  " if controls[-1]["detected"] else "MISSED    ") + controls[-1]["damage"] + "  by " + "; ".join(new_bad))
    fails = len(rep.failures) + sum(not c["detected"] for c in controls)
    print(f"\n{len(rep.items)} checks, {len(rep.failures)} failures"
          + (f"; {len(controls)} damaged copies, {sum(c['detected'] for c in controls)} detected" if controls else ""))
    if a.json:
        pathlib.Path(a.json).write_text(json.dumps({"passed": fails == 0, "checks": rep.items, "controls": controls}, indent=1), encoding="utf-8")
    sys.exit(1 if fails else 0)


if __name__ == "__main__":
    main()
