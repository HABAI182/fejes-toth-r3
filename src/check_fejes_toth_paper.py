"""Consistency check of paper/fejes_toth_r3.tex and README.md against the Lean sources.

Only the standard library is used.  All table and identity checks are exact.  If Node.js and the package
katex are available (workspace/logs/katex/node_modules, or the folder given by KATEX_MODULES), every
formula of the paper is parsed with KaTeX; otherwise this check is reported as skipped.
The check is also run on deliberately damaged copies, and each of them must be rejected.
Options: --json FILE writes the results; --tex, --readme check other files; --no-self-test leaves out the
damaged copies.
"""
import argparse, hashlib, json, math, os, pathlib, re, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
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


PLACEHOLDERS = ["[CITATION", "TODO", "TBD", "PLACEHOLDER", "FIXME", "[AUTHOR", "[EMAIL", "[AFFILIATION", "[DOI", "[LICENSE",
                "[LICENCE", "[DATE", "[REPOSITORY", "Author name", "??"]
EMAIL = "hebailian@zju.edu.cn"
PACKAGES = {"amsmath", "amssymb", "amsthm", "mathtools", "booktabs", "hyperref", "geometry", "microtype", "enumitem"}
KATEX = pathlib.Path(os.environ.get("KATEX_MODULES") or ROOT / "workspace" / "logs" / "katex" / "node_modules")
DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|public|nonrec)\s+)*"
                  r"(?:theorem|lemma|def|abbrev|structure|inductive)\s+([^\s:({\[]+)", re.M)


class Report:
    def __init__(self):
        self.items, self.skipped = [], []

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


PARTS = [("core", "FejesToth"), ("extras", "FejesToth.AuditExtras"), ("nogo", "FejesToth.NoGoDim4"),
         ("discrete", "FejesToth.DiscreteAsymptotic")]


def part_of(mod):
    head = mod.split(".")[0]
    return {"AuditExtras": "extras", "NoGoDim4": "nogo", "DiscreteAsymptotic": "discrete"}.get(head, "core")


def lean_index():
    """Modules (dotted, without the FejesToth prefix), declared names, and modules and modules with
    declarations in each part.  The root module FejesToth.lean belongs to the core part."""
    mods, decls = set(), set()
    count = {k: [0, 0] for k, _ in PARTS}
    count["core"][0] += 1
    for f in LEAN.rglob("*.lean"):
        rel = f.relative_to(LEAN).with_suffix("")
        m = ".".join(rel.parts)
        mods.add(m)
        found = set(DECL.findall(read(f)))
        count[part_of(m)][0] += 1
        count[part_of(m)][1] += bool(found)
        if not re.fullmatch(r"Certs\.Shard\d\d", m):
            decls |= found
    return mods, decls, count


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


def check_counts(rep, tex, readme, count):
    """The tables of the parts: modules, constants and replayed modules."""
    want = {root: tuple(count[k]) for k, root in PARTS}
    total = [sum(v[i] for v in want.values()) for i in (0, 1)]
    body = re.search(r"\\label\{tab:parts\}(.*?)\\end\{tabular\}", tex, re.S)
    num = lambda c: int(c.strip().strip("$"))
    in_tex, in_md, sums = {}, {}, {}
    for line in body[1].split("\n") if body else []:
        c = line.rstrip().removesuffix("\\\\").split("&")
        if len(c) == 5 and "$" in c[2]:
            m = re.search(r"\\lean\{([^}]*)\}", c[1])
            (in_tex if m else sums)[m[1] if m else "paper"] = tuple(map(num, (c[2], c[4], c[3])))
    for line in readme.split("\n"):
        c = [x.strip() for x in line.strip().strip("|").split("|")]
        if len(c) == 5 and c[2].isdigit():
            (in_md if c[1] else sums)[c[1].strip("`") if c[1] else "README"] = (int(c[2]), int(c[4]), int(c[3]))
    for label, got in (("paper", in_tex), ("README", in_md)):
        rep(f"module counts in the {label}: " + ", ".join(f"{k} {v[0]}/{v[1]}" for k, v in want.items()),
            {k: v[:2] for k, v in got.items()} == want, (got, want))
        s = sums.get(label, (0, 0, 0))
        rep(f"totals in the {label}: {total[0]} modules, {total[1]} with declarations",
            s[:2] == tuple(total) and s[2] == sum(v[2] for v in got.values()), (s, total))
    rep("number of constants agrees in paper and README", in_tex == in_md and sums.get("paper") == sums.get("README"))
    flat = tex.replace("$", "")
    said = {"modules": [int(x) for x in re.findall(r"consists of the (\d+)\s+modules", flat)],
            "constants": [int(x) for x in re.findall(r"all (\d+)\s+constants", flat)],
            "replayed": [int(x) for x in re.findall(r"each of the (\d+)\s+modules with declarations", flat)
                         + re.findall(r"all (\d+)\s+were\s+accepted", flat) + re.findall(r"All (\d+)\s+modules\s+with\s+declarations", readme)],
            "discrete": [int(x) for x in re.findall(r"in the (\d+) modules described", flat)]}
    ok = (said["modules"] == [total[0]] and said["constants"] == [sums.get("paper", (0, 0, 0))[2]] and said["replayed"] == [total[1]] * 3
          and said["discrete"] == [want["FejesToth.DiscreteAsymptotic"][0]])
    rep("counts in the running text", ok, said)
    rep("60 certificate modules", len(list((LEAN / "Certs").glob("Shard*.lean"))) == 60)


# ---------------------------------------------------------------- the certificate for d >= 4

def nogo_data():
    """Triples, matrices and interior terms of the certificate, read from the Lean sources."""
    asm, dat = read(LEAN / "NoGoDim4" / "Assembly.lean"), read(LEAN / "NoGoDim4" / "CertData.lean")
    trs = [tuple(map(int, x)) for x in re.findall(r"\((\d), (\d), (\d), (\d+)\)", asm.split("def trs")[1].split("theorem trs_ok")[0])]
    m = re.search(r"\(a := (\d+)\) \(b := (\d+)\) \(c := (\d+)\) \(a' := (\d+)\) \(b' := (\d+)\) \(c' := (\d+)\)", asm)
    Y = tuple(map(int, m.groups()))
    items = [(n == "true", int(p), int(q), int(r), int(a), int(b), int(c)) for n, p, q, r, a, b, c in
             re.findall(r"\u27e8(true|false), (\d), (\d), (\d), (-?\d+), (-?\d+), (-?\d+),", dat)]
    return trs, Y, items


def nogo_numbers(trs, Y, items):
    """Smallest margin over the modes, threshold of the tail estimate, T0 and T1, in floating point."""
    s = [math.pi / 36, 13 * math.pi / 450, math.pi / 2 - math.pi / 36, math.pi / 2 - 13 * math.pi / 450, math.pi / 2]
    dih = lambda p, q, r: (math.cos(r) - math.cos(p) * math.cos(q)) / (math.sin(p) * math.sin(q))
    cs = [(-1 if n else 1) * dih(s[p], s[q], s[r]) for n, p, q, r, *_ in items]
    ws = [i[4:] for i in items]
    P0, P1, worst = [1.0] * len(cs), cs[:], math.inf
    for m in range(2001):
        sg = (-1) ** m
        a, b, c = (Y[k] + sg * Y[k + 3] - sum(w[k] * p for w, p in zip(ws, P0)) for k in range(3))
        worst = min(worst, (a * c - b * b / 4) / (a + c) if min(a, c) > 0 else -1)
        P0, P1 = P1, [((2 * m + 3) * x * v - (m + 1) * u) / (m + 2) for x, u, v in zip(cs, P0, P1)]
    size = [sum(abs(w[k]) / math.sqrt(1 - x * x) for w, x in zip(ws, cs)) for k in range(3)]

    def tail(m):
        z = math.sqrt(math.pi / (2 * m))
        return all((a := Y[0] + sg * Y[3] - z * size[0]) > 0 and (c := Y[2] + sg * Y[5] - z * size[2]) > 0
                   and (Y[1] + sg * Y[4] + z * size[1]) ** 2 <= 4 * a * c for sg in (1, -1))
    start = next(m for m in range(1, 10 ** 5) if tail(m))
    psi = lambda a: math.pi / 2 * math.sin(a) ** 2 - a
    q0 = lambda a, c: (1 - c * c) * psi(a) / 2 + c * c * a
    q1 = lambda a, c: -1.5 * c * c * psi(a)
    h = math.pi / 2

    def f0(i, j, c):
        if i < 2:
            return s[j - 2] - h + q0(s[i], c) if j < 4 else q0(s[i], c) - h
        return h * (c * c - 1) - q0(s[i - 2], c) - (q0(s[j - 2], c) if j < 4 else 0)

    def f1(i, j, c):
        if i < 2:
            return q1(s[i], c) - (psi(s[j - 2]) / 2 if j < 4 else 0)
        return -q1(s[i - 2], c) - (q1(s[j - 2], c) if j < 4 else 0)
    tri = lambda f, p, q, r: f(p, q, dih(s[p], s[q], s[r])) + f(p, r, dih(s[p], s[r], s[q])) + f(q, r, dih(s[q], s[r], s[p]))
    a, b = s[:2]
    up, dn = (lambda x, y: psi(y - x) - psi(x) - psi(y)), (lambda x, y: psi(x + y) - psi(x) - psi(y))
    T0 = 2 * a * (Y[0] + Y[1]) + 2 * b * Y[2] - sum(w * (tri(f0, p, q, r) + s[p] + s[q] + s[r]) for p, q, r, w in trs)
    T1 = (Y[0] * up(a, a) + Y[1] * up(a, b) + Y[2] * up(b, b) + Y[3] * dn(a, a) + Y[4] * dn(a, b) + Y[5] * dn(b, b)
          - sum(w * tri(f1, p, q, r) for p, q, r, w in trs))
    return worst, start, T0, T1


def check_nogo(rep, tex, nogo):
    (trs, Y, items), (worst, start, T0, T1) = nogo
    deg = {"5": 0, "5.2": 1, "85": 2, "84.8": 3, "90": 4}
    body = re.search(r"\\label\{tab:triples\}(.*?)\\end\{tabular\}", tex, re.S)
    got = [tuple(deg.get(x.strip(), -1) for x in a.split(",\\,")) + (int(w),) for a, w in
           re.findall(r"\$\(([^)]*)\)\$ & \$(\d+)\$", body[1] if body else "")]
    rep(f"the {len(trs)} triples and weights agree with NoGoDim4.Assembly", len(trs) == 10 and sorted(got) == sorted(trs), (got, trs))
    mats = [tuple(map(int, m)) for m in re.findall(r"\\begin\{pmatrix\}(\d+)&(\d+)\\\\(\d+)&(\d+)\\end\{pmatrix\}", tex)]
    want = [(Y[k], Y[k + 1] // 2, Y[k + 1] // 2, Y[k + 2]) for k in (0, 3)]
    rep("the matrices Y_0 and Y_pi agree with NoGoDim4.Assembly", mats == want and Y[1] % 2 == Y[4] % 2 == 0, (mats, want))
    psd = lambda a, b, d: a >= 0 and d >= 0 and a * d >= b * b
    (a, b, _, d), (e, f, _, g) = want
    rep("Y_0 + Y_pi and Y_0 - Y_pi positive semidefinite, Y_pi not", psd(a + e, b + f, d + g) and psd(a - e, b - f, d - g) and not psd(e, f, g))
    flat = tex.replace("$", "")
    rep("number of interior terms", len(items) == 20 and len(re.findall(r"\\sum_\{i=1\}\^\{20\}", tex)) == 3, len(items))
    rep("modes 0 to 2000 positive (floating point)", worst > 1, worst)
    rep(f"tail estimate suffices from m = {start} (floating point)", f"suffices already for m\\ge{start}." in flat)
    lean = read(LEAN / "NoGoDim4" / "Cert.lean")
    rep("range of the mode check in Lean", "(hm : m < 2000)" in lean and "checked for m<2000 " in flat and "For m\\ge2000 it" in flat)
    said = [f"T_0\\approx{T0:.2f}", f"T_1\\approx{T1:.2f}", f"about {(T0 + T1) / 1e5:.5f} for d=4", f"slope about {T1 / 2e5:.6f} in"]
    rep("values of T_0, T_1 and of the slope", T0 < 0 and T1 < 0 and all(x in flat for x in said), [x for x in said if x not in flat])


EXTERNAL = {"sorry", "native_decide", "decide +kernel", "#print axioms", "propext", "Classical.choice", "Quot.sound",
            "leanchecker", "FejesToth", "lake build FejesToth", "leanchecker FejesToth"}


def check_names(rep, tex, readme, mods, decls):
    names = re.findall(r"\\lean\{([^}]*)\}", tex.split("\\begin{document}")[-1])
    short = {m.split(".", 1)[1] for m in mods if re.match(r"(NoGoDim4|DiscreteAsymptotic)\.", m)}
    known = lambda n: n in mods or n in decls or n in EXTERNAL or n in short or n.removeprefix("FejesToth.") in mods | decls
    rep(f"Lean names in the paper exist ({len(set(names))} distinct)", names and all(map(known, names)), sorted({n for n in names if not known(n)}))
    code = re.sub(r"```.*?```", "", readme, flags=re.S)
    ticks = [t for t in re.findall(r"`([^`\n]+)`", code)]
    bad = []
    for t in ticks:
        if re.fullmatch(r"[A-Za-z0-9_./*-]+\.(lean|py|tex)|[A-Za-z]+(/[A-Za-z]+)*/", t):
            cand = [ROOT, LEAN]
            if not any((list(c.glob(t)) if "*" in t else (c / t).exists()) for c in cand):
                bad.append(t)
        elif re.fullmatch(r"[A-Za-z]\w+_\w+|[A-Z][a-z]+\w*[A-Z0-9]\w*|target\w+", t) and not known(t):
            if not (re.fullmatch(r"Shard\d\d", t) and f"Certs.{t}" in mods):
                bad.append(t)
    rep(f"files and Lean names in the README exist ({len(set(ticks))} code spans)", not bad, bad)
    table = re.findall(r"^\| [^|]* \| `([\w.]+)` \| `FejesToth/([\w/]+)\.lean` \|", readme, re.M)
    bad = [m for m in table if not (LEAN / f"{m[1]}.lean").exists()
           or not re.search(rf"^(?:theorem|lemma) {re.escape(m[0])}\s", read(LEAN / f"{m[1]}.lean"), re.M)]
    rep(f"README: the {len(table)} results are declared in the named files", len(table) >= 20 and not bad, bad)
    main = re.search(r"\\label\{tab:theorems\}(.*?)\\end\{tabular\}", tex, re.S)
    listed = set(re.findall(r"\\lean\{([^}]*)\}", main[1].rsplit("prop:psd", 1)[0] if main else ""))
    audit = set(re.findall(r"^#print axioms FejesToth\.(?:NoGo\.|Discrete\.)?(\S+)", read(ROOT / "workspace" / "s13_axioms_check.lean"), re.M))
    rep(f"the axioms of the {len(listed)} listed results are printed by the audit file", len(listed) == 19 and listed <= audit, sorted(listed - audit))
    ranges = {f"Certs.Shard{i:02d}" for i in range(1, 61)} | {f"SinTable.Part{i}" for i in range(1, 5)}
    for label, pre in (("tab:files", ""), ("tab:files-nogo", "NoGoDim4."), ("tab:files-discrete", "DiscreteAsymptotic.")):
        body = re.search(r"\\label\{" + label + r"\}(.*?)\\end\{tabular\}", tex, re.S)
        got = [pre + n for n in re.findall(r"\\lean\{([^}]*)\}", body[1] if body else "")]
        want = {m for m in mods if (m.startswith(pre) if pre else not re.match(r"(NoGoDim4|DiscreteAsymptotic)\.", m))}
        full = set(got) | (ranges if not pre else set())
        rep(f"file map {label} lists exactly the {len(want)} modules", full == want and len(got) == len(set(got)), sorted(full ^ want))
    for label, txt in (("paper", tex), ("README", readme)):
        targets = set(re.findall(r"(?:lake build|leanchecker) FejesToth\.([\w.]+)", txt)) - {"Certs.Shard"}
        rep(f"build targets in the {label} exist", targets and targets <= mods, sorted(targets - mods))
    paths = re.findall(r"\\file\{([^}]*)\}", tex) + re.findall(r"\bworkspace/[\w./]+\.lean|\bsrc/[\w./]+\.py", tex + readme)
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
    downarrow equiv notin not i R Z S pm partial operatorname textwidth dd email address date textup begingroup raggedright let tabularnewline alph
    arcsin sqrt ge approx Gamma dim lfloor rfloor Bigl Bigr nmid nu mu texorpdfstring c circ psi""".split())
    used = set(re.findall(r"\\([A-Za-z]+)", body)) | {"R"}
    rep("control sequences known", used <= std | pre, sorted(used - std - pre))
    pk = [x.strip() for g in re.findall(r"\\usepackage(?:\[[^\]]*\])?\{([^}]*)\}", tex) for x in g.split(",")]
    rep("only standard packages, no external files", set(pk) <= PACKAGES and
        not re.search(r"\\(?:input|include|includegraphics|bibliography|addbibresource)\b", tex), sorted(set(pk) - PACKAGES))
    rep("author, affiliation, e-mail address and date", all(x in tex for x in
        ("\\author{Bailian He}", "\\address{Zhejiang University}", "\\email{%s}" % EMAIL, "\\date{December 2026}")))
    rep("document is complete", all(x in tex for x in ("\\begin{abstract}", "\\maketitle", "\\begin{thebibliography}", "\\end{document}")))
    # rows of every tabular have as many cells as the column specification
    bad = []
    for spec, b in re.findall(r"\\begin\{tabular\}\{((?:[^{}]|\{(?:[^{}]|\{[^{}]*\})*\})*)\}(.*?)\\end\{tabular\}", tex, re.S):
        s = re.sub(r"\*\{(\d+)\}\{(\w)\}", lambda m: m[2] * int(m[1]), spec); s = re.sub(r"p\{[^}]*\}", "p", s); s = re.sub(r"@\{[^}]*\}", "", s)
        for line in b.split("\n"):
            if line.rstrip().endswith("\\\\"):
                k = line.replace("\\&", "").count("&") + 1 + sum(int(x) - 1 for x in re.findall(r"\\multicolumn\{(\d+)\}", line))
                if k != len(s):
                    bad.append((s, line[:50]))
    rep("table rows match their column specifications", not bad, bad[:3])


NODE = """
const katex = require(process.argv[1] + '/katex');
const [macros, items] = JSON.parse(require('fs').readFileSync(0, 'utf8'));
const bad = [];
for (const [display, s] of items) {
  try { katex.renderToString(s, {displayMode: display, throwOnError: true, strict: false, macros: {...macros}}); }
  catch (e) { bad.push(s.slice(0, 60) + ' : ' + e.message.slice(0, 100)); }
}
console.log(JSON.stringify(bad));
"""


def formulas(raw):
    """All formulas of the document as pairs (display, source)."""
    t = strip_tex_comments(raw).split("\\begin{document}")[-1]
    t = re.sub(r"\\begin\{verbatim\}.*?\\end\{verbatim\}", "", t, flags=re.S)
    t = re.sub(r"\\(?:lean|file|url|label)\{[^}]*\}", "", t)
    out = []

    def env(m):
        name = m[1].rstrip("*")
        out.append((True, m[2] if name == "equation" else
                    "\\begin{%s}%s\\end{%s}" % (("gather*" if name == "multline" else name + "*"), m[2], ("gather*" if name == "multline" else name + "*"))))
        return " "

    def keep(display):
        return lambda m: out.append((display, m[1])) or " "
    t = re.sub(r"\\begin\{((?:equation|align|multline|gather)\*?)\}(.*?)\\end\{\1\}", env, t, flags=re.S)
    t = re.sub(r"(?<!\\)\\\[(.*?)\\\]", keep(True), t, flags=re.S)
    re.sub(r"(?<!\\)\$(.*?)(?<!\\)\$", keep(False), t, flags=re.S)
    return out


def check_katex(rep, raw):
    node = shutil.which("node")
    if not node or not (KATEX / "katex").is_dir():
        rep.skipped.append("KaTeX: Node.js or the package katex not found")
        return
    macros = {}
    for m in re.finditer(r"^\\newcommand\{(\\[A-Za-z]+)\}(?:\[\d\])?\{(.*)\}$", raw, re.M):
        macros[m[1]] = m[2]
    items = formulas(raw)
    r = subprocess.run([node, "-e", NODE, str(KATEX)], input=json.dumps([macros, items]), capture_output=True, text=True, encoding="utf-8")
    bad = json.loads(r.stdout) if r.returncode == 0 else [r.stderr[-300:]]
    rep(f"KaTeX parses all {len(items)} formulas", len(items) > 1200 and not bad, bad[:3])


def check_text(rep, name, t):
    hits = [m[0] for p in FORBIDDEN for m in re.finditer(p, t, re.I)]
    rep(f"{name}: no forbidden words", not hits, hits)
    rep(f"{name}: ASCII only", t.isascii(), [c for c in t if ord(c) > 127][:5])
    rep(f"{name}: statement hash", SHA in t and all(h == SHA for h in re.findall(r"\b[0-9a-f]{64}\b", t)))
    rep(f"{name}: no placeholders", not any(p in t for p in PLACEHOLDERS), [p for p in PLACEHOLDERS if p in t])
    rep(f"{name}: only the author's e-mail address, no local path", set(re.findall(r"[\w.]+@[\w.]+\.[A-Za-z]{2,}", t)) == {EMAIL}
        and not re.search(r"\b[CD]:\\", t))


def run(raw, readme, shared):
    rep = Report()
    tex = strip_tex_comments(raw)
    V, C, R, mods, decls, count, cert, nogo, fixed = shared
    rep.items += fixed
    check_tables(rep, tex, V, C, R)
    check_certificate_numbers(rep, tex, readme, cert)
    check_counts(rep, tex, readme, count)
    check_nogo(rep, tex, nogo)
    check_names(rep, tex, readme, mods, decls)
    check_latex(rep, raw)
    check_katex(rep, raw)
    check_text(rep, "paper", raw)
    check_text(rep, "README", readme)
    tool = read(ROOT / "lean-toolchain").strip()
    rep("toolchain", tool in raw and tool in readme, tool)
    return rep


# (name, file, old text, new text)
DAMAGE = [("table entry", "tex", "$-641$", "$-614$"), ("table sign", "tex", "$V_{03}$ & $-202$", "$V_{03}$ & $202$"),
    ("C entry", "tex", "$5514$", "$5541$"), ("block entry", "tex", "$14200.00$", "$14201.00$"),
    ("theorem name", "tex", r"\lean{kernel_psd}", r"\lean{kernel_psd_strong}"), ("module name", "tex", r"\lean{CertLoops}", r"\lean{CertLoop}"),
    ("theorem name", "tex", r"\lean{no_three_point_kernel_gap}", r"\lean{no_three_point_kernel_gaps}"),
    ("omitted module", "tex", r"\lean{FrameMin}, ", ""), ("module in the wrong table", "tex", r"\lean{Gap}, ", r"\lean{Gap}, \lean{NearSet}, "),
    ("module count", "tex", "$38$ & $778$", "$37$ & $778$"), ("module count", "readme", "| 28 | 873 |", "| 27 | 873 |"),
    ("constant count", "readme", "| 38 | 778 |", "| 38 | 779 |"), ("total", "tex", "the $173$ modules", "the $172$ modules"),
    ("replay count", "tex", "all $170$ were", "all $171$ were"),
    ("leaf count", "tex", "$39249$", "$39339$"), ("region row", "tex", "$13381$", "$13380$"),
    ("weight of a triple", "tex", "$60654$", "$60645$"), ("matrix entry", "tex", "12596", "12569"), ("tail threshold", "tex", "$m\\ge1598$", "$m\\ge1498$"),
    ("value of T_0", "tex", "-65.84", "-65.48"),
    ("reference", "tex", r"\ref{lem:frame}", r"\ref{lem:frames}"), ("citation", "tex", r"\cite{BilykDai2019}", r"\cite{BilykDai2018}"),
    ("uncited entry", "tex", r"\cite{BilykDai2019}", ""), ("brace", "tex", r"\begin{abstract}", r"\begin{abstract}{"),
    ("environment", "tex", r"\end{corollary}", ""), ("hash", "tex", SHA, SHA[:-1] + "8"), ("hash", "readme", SHA, SHA[:-1] + "8"),
    ("forbidden word", "tex", "\\maketitle", "\\maketitle A breakthrough."), ("theorem name", "readme", "`target_proof`", "`target_prof`"),
    ("wrong file", "readme", "`FejesToth/NoGoDim4/Gap.lean`", "`FejesToth/NoGoDim4/Dual.lean`"),
    ("file name", "readme", "`FejesToth/Dim2.lean`", "`FejesToth/Dim3.lean`"), ("math mode", "tex", "$39249$", "$39249"),
    ("formula", "tex", r"C_d=\frac{(d-1)\pi}{2d}", r"C_d=\frac{(d-1)\pi}2d}{"), ("formula argument", "tex", r"\sqrt{Ct}", r"\sqrt[{Ct}"),
    ("placeholder", "tex", r"\date{December 2026}", r"\date{TBD}"), ("placeholder", "readme", "Bailian He", "[AUTHOR]"),
    ("author", "tex", r"\author{Bailian He}", r"\author{}"), ("package", "tex", r"\usepackage{booktabs}", r"\usepackage{booktabs}\usepackage{tikz}")]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--tex", default=ROOT / "paper" / "fejes_toth_r3.tex")
    ap.add_argument("--readme", default=ROOT / "README.md")
    ap.add_argument("--json")
    ap.add_argument("--no-self-test", action="store_true")
    a = ap.parse_args()
    # Checks which do not depend on the two texts are done once.
    V, C, R = (lean_rows(n) for n in ("vRow", "cRow", "rRow"))
    fixed = Report()
    fixed("SHA256 of FejesToth/Statement.lean", hashlib.sha256((LEAN / "Statement.lean").read_bytes()).hexdigest() == SHA)
    check_math(fixed, V, C, R)
    nogo = nogo_data()
    shared = (V, C, R, *lean_index(), decode_certificates(), (nogo, nogo_numbers(*nogo)), fixed.items)
    src = {"tex": read(a.tex), "readme": read(a.readme)}
    rep = run(src["tex"], src["readme"], shared)
    for i in rep.items:
        print(("PASS  " if i["ok"] else "FAIL  ") + i["check"] + ("" if i["ok"] else "   " + i["detail"]))
    for s in rep.skipped:
        print("SKIP  " + s)
    controls = []
    if not a.no_self_test:
        before = {f["check"] for f in rep.failures}

        def control(d):
            name, which, old, new = d
            damaged = {**src, which: src[which].replace(old, new, 1)}
            bad = [b["check"] for b in run(damaged["tex"], damaged["readme"], shared).failures if b["check"] not in before]
            return {"damage": f"{name} ({which})", "detected": old in src[which] and bool(bad), "by": bad}
        with ThreadPoolExecutor(4) as ex:
            controls = list(ex.map(control, DAMAGE))
        for c in controls:
            print(("DETECTED  " if c["detected"] else "MISSED    ") + c["damage"] + "  by " + "; ".join(c["by"]))
    fails = len(rep.failures) + sum(not c["detected"] for c in controls)
    print(f"\n{len(rep.items)} checks, {len(rep.failures)} failures, {len(rep.skipped)} skipped"
          + (f"; {len(controls)} damaged copies, {sum(c['detected'] for c in controls)} detected" if controls else ""))
    if a.json:
        pathlib.Path(a.json).write_text(json.dumps({"passed": fails == 0, "checks": rep.items, "skipped": rep.skipped, "controls": controls},
                                                   indent=1), encoding="utf-8")
    sys.exit(1 if fails else 0)


if __name__ == "__main__":
    main()
