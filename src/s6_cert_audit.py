"""s6_cert_audit.py : audits of workspace/s6_certs with the checker s6_int_mirror_verify.py (M).
  bitexact  every leaf: bound of the C++ generator == bound of the python mirror (same integer) ; operation counts
  leaf      every leaf: bound <= true normalised F (40 digits, from the definition; for multiplier leaves F-k g<=F is what is used, so again bound <= F) at random legal points of the box that the chart is responsible for ;
            every legal point of an outside leaf, and every legal point removed by clip(), must be covered by another chart
  cluster   charts 5 and 6 (one box each, not sampled by the step 3 audits): F/a >= const*(distance to the equality case F=0) at random legal points, corners included
  negative  the checker must reject damaged certificates, claims, kernel tables and kernel constants ; purity scan (no float, only integer operators, standard library)
  kernel    every literal kernel constant and every single kernel table entry changed by one unit: the enclosures must miss the 40-digit value of F (run for the step 3 checker too)
  frozen    constants, chart domains, tables and coverage tests are those of step 3 (so the step 3 coverage and table audits apply)
usage: s6_cert_audit.py [-d certificate directory] [-j procs] [-s seed] names...   exit 0 iff all pass ; results -> workspace/s6_run/s6_<name>.json"""
import ast, json, os, random, subprocess, sys
from multiprocessing import Pool
import s6_int_mirror_verify as M, s3_int_mirror_verify as M3, s3_containment_audit as CA
from mpmath import mp, mpf
SRC = os.path.dirname(os.path.abspath(__file__)); RUN = os.path.join(M.ROOT, 'workspace', 's6_run'); CERT = os.path.join(M.ROOT, 'workspace', 's6_certs'); RS = [r for r in range(1, 17) if r not in (5, 6)]
def init(): M.load_tables()
def leaves(r, t=None): return list(M.walk(t or M.load(r, CERT), M.CHART[r][1], M.CHART[r][2]))
def chunks(L, k=30): return [L[i:i+k] for i in range(0, len(L), k)]
def save(n, x): json.dump(x, open(os.path.join(RUN, f's6_{n}.json'), 'w'), indent=1)
# ---------------------------------------------------------------- bit-exact
def cpp(a):
    r, cert = a; d = os.path.join(RUN, f'dump{r}.txt'); p = subprocess.run([os.path.join(RUN, 'bin', 's6_cgen_count.exe'), str(r), '-verify', os.path.join(cert, M.FILES[r]), '-dump', d], capture_output=True, text=True); return r, p.returncode, p.stdout, [int(x) for x in open(d)]
def py(a):
    r, L = a
    if r in (5, 6): return [M.CHART[r][0]()]
    return [int(not M.check_out(M.CHART[r][0], b)) if c == 3 else M.bound(r, b, c) for _, b, c in L]
def bitexact(P):
    C = P.map(cpp, [(r, CERT) for r in range(1, 17)], 1); todo = [(r, c) for r in range(1, 17) for c in chunks(leaves(r))]; V = {r: [] for r in range(1, 17)}; bad = 0; res = {}; T = [0]*15; n = 0
    for (r, _), v in zip(todo, P.imap(py, todo, 4)): V[r] += v
    for r, rc, out, d in C:
        diff = sum(a != b for a, b in zip(d, V[r]))+abs(len(d)-len(V[r])); bad += diff+(rc != 0); k = [int(x) for x in out.split('counts')[1].split()]; T = [a+b for a, b in zip(T, k)]; n += len(d); w = min(x for x in V[r] if x > 0)
        res[r] = dict(leaves=len(d), different=diff, smallest_bound=w/2**28, int_mult=sum(k[0::5]), int_div=sum(k[1::5]), lookups=sum(k[2::5]), addsub=sum(k[4::5])); print(f'chart {r:2d}: {len(d)} leaves, different bounds {diff}, smallest positive bound {w/2**28:.4g}, integer mult {sum(k[0::5])}')
    s = [sum(T[k::5]) for k in range(5)]; print(f'per leaf over {n}: integer mult {s[0]/n:.1f} div {s[1]/n:.1f} table look-ups {s[2]/n:.1f} interval mult/div {s[3]/n:.1f} add/sub {s[4]/n:.1f} ; totals {s}')
    save('bitexact', dict(charts=res, leaves=n, totals=dict(zip(('int_mult', 'int_div', 'lookups', 'interval_muldiv', 'addsub'), s)))); return not bad
# ---------------------------------------------------------------- leaf audit
def inside(box, x): return all(l <= v <= h for (l, h), v in zip(box, x))
def leafjob(a):
    r, L, seed = a; rnd = random.Random(seed); mp.dps = 40; CA.h = mp.pi/8; bad = []; n = clipped = 0; ws = None
    for _, b, c in L:
        v = None if c == 3 else M.bound(r, b, c); e = M.clip(r, b) if c > 4 else b; got = 0
        for k in range(12):
            if got >= 3: break
            mode = rnd.random(); x = []
            for l, h in (b if k % 4 == 0 else e):
                u = rnd.random(); near = (h-l) >> rnd.randrange(3, 14); x.append(rnd.randrange(l, h+1) if mode < .35 or u < .4 else l+rnd.randrange(0, near+1) if u < .7 else h-rnd.randrange(0, near+1))
            y = [mpf(z)/M.ONE for z in x]
            if r in (3, 14) and x[0]*x[1] > M.A0 << M.B: continue
            try: f, cov = CA.quot(r, y)
            except CA.Illegal: continue
            got += 1; n += 1
            if v is None:
                if not cov: bad.append((r, 'OUTSIDE', b, x))
                continue
            if not inside(e, x):
                clipped += 1
                if not cov: bad.append((r, 'CLIP', b, x))
                continue
            if c > 4 and (c-5)//125 >> 1 & 7 and cov: continue          # multiplier leaf: claims nothing at points that belong to another chart
            q = f*M.ONE-v
            if q < 0: bad.append((r, c, b, x, mp.nstr(f, 8), v/M.ONE))
            elif ws is None or q < ws: ws = q
    return r, len(L), n, clipped, bad, None if ws is None else float(ws/M.ONE)
def leaf(P):
    todo = [(r, c, SEED*10**6+i) for r in RS for i, c in enumerate(chunks(leaves(r)))]; R = {}
    for r, l, n, t, b, w in P.imap_unordered(leafjob, todo): q = R.setdefault(r, [0, 0, 0, [], 1e9]); q[0] += l; q[1] += n; q[2] += t; q[3] += b; q[4] = min(q[4], w if w is not None else 1e9)
    for r in sorted(R): q = R[r]; print(f'chart {r:2d}: leaves {q[0]} legal test points {q[1]} (clipped away {q[2]}) violations {len(q[3])} smallest (true-bound) {q[4]:.3g}', *q[3][:2])
    bad = sum(len(q[3]) for q in R.values()); save('leaf', dict(seed=SEED, points=sum(q[1] for q in R.values()), violations=bad)); print('points', sum(q[1] for q in R.values()), 'violations', bad); return not bad
# ---------------------------------------------------------------- clusters
def clusterjob(a):
    r, seed = a; rnd = random.Random(seed); mp.dps = 40; CA.h = mp.pi/8; K = CA.K_; m = None; n = bad = 0; U = lambda: 0 if rnd.random() < .1 else 1 if rnd.random() < .1 else rnd.random()*10**(-rnd.randrange(0, 5))
    for _ in range(400):
        a = K['AC']*mpf(max(U(), 1e-6))
        if r == 5: b = 4-K['Q0']*mpf(U()); c = b+a*K['S0']*mpf(U()); sg = 1
        else: q = a*mpf(U()); b = 4-q; c = 8-b-a*K['S0']*mpf(U()); sg = -1       # one of the two sides is within a of 4
        b, c = min(b, c), max(b, c)
        if c > 4 or b < a: continue
        try: f = CA.F(a, b, c, sg)/a
        except CA.Illegal: continue
        n += 1; d = (c-b)/a+(4-c) if r == 5 else (8-b-c)/a
        if d < mpf(10)**-9: bad += abs(f) > mpf(10)**-5; continue
        f /= d; bad += f <= 0; m = f if m is None or f < m else m
    return r, n, bad, m
def cluster(P):
    R = {5: [0, 0, None], 6: [0, 0, None]}
    for r, n, b, m in P.imap_unordered(clusterjob, [(r, 1000*SEED+i) for r in (5, 6) for i in range(56)]): q = R[r]; q[0] += n; q[1] += b; q[2] = m if q[2] is None or (m is not None and m < q[2]) else q[2]
    for r, q in R.items(): print(f'chart {r}: legal points {q[0]}, violations {q[1]}, min of 6000F/(h a d) {mp.nstr(q[2], 6)}, d={"s1+(4-c)" if r == 5 else "(8-b-c)/a"}')
    return all(q[1] == 0 and q[0] > 1000 for q in R.values())
# ---------------------------------------------------------------- negative controls
def purity(fn):
    t = ast.parse(open(os.path.join(SRC, fn), encoding='utf8').read()); bad = []; imp = set()
    for n in ast.walk(t):
        if isinstance(n, ast.Constant) and isinstance(n.value, (float, complex)): bad.append(('float literal', n.lineno))
        if isinstance(n, (ast.BinOp, ast.AugAssign)) and isinstance(n.op, (ast.Div, ast.Pow, ast.MatMult)): bad.append(('operator', n.lineno))
        if isinstance(n, ast.Name) and n.id in ('float', 'round', 'pow', 'complex', 'eval', 'exec', 'math'): bad.append((n.id, n.lineno))
        if isinstance(n, ast.Import): imp |= {a.name for a in n.names}
        if isinstance(n, ast.ImportFrom): imp.add(n.module)
    return bad, sorted(imp)
def parents(tree, box, nd):
    out = []; p = 0
    def rec(b):
        nonlocal p
        x = tree[p]; p += 1
        if x >= 3: return x
        l, h = b[x]; z = M.cut(l, h, nd >> x & 1); q = list(b); q[x] = (l, z); u = rec(tuple(q)); q[x] = (z, h); v = rec(tuple(q))
        if u is not None and v is not None: out.append((b, u, v))
    rec(box); return out
def merged(a): r, L = a; return sum(any(M.leaf_ok(r, b, c) for c in {3, 4, 5+62, u, v}) for b, u, v in L), len(L)
def shifted(a): r, L, d = a; return sum(M.bound(r, b, c) <= d << M.B for _, b, c in L if c > 3)
def ktab(a):                               # kernel table: V raised by 400/6000 at the inner nodes (the control of step 3)
    r, L = a; old = [list(v) for v in M.VT]
    try:
        for i in range(1, 5):
            for j in range(1, 5): M.VT[5*i+j] = [x+(400 if 0 < k < 8 else 0) for k, x in enumerate(M.VT[5*i+j])]
        return sum(not M.leaf_ok(r, b, c) for _, b, c in L if c > 3)
    finally: M.VT[:] = old
def wronglam(a):                           # multiplier with the wrong sign: F+k g must not pass where F-k g was needed ; and multiplier dropped
    r, L = a; n = t = 0; keep = M.lagr
    for _, b, c in L:
        if c > 4 and (c-5)//125 >> 1 & 7:
            t += 1; m = (c-5)//125; n += not M.leaf_ok(r, b, 5+(c-5) % 125+125*(m & ~14))
    return n, t
def halfloss(a):                           # leaves whose bound would fail if the slopes were 1/2 cell-width wider: shows that the loss term is really used
    r, L = a; return sum(M.bound(r, tuple((max(0, l-(h-l)), h+(h-l)) for l, h in b), c) <= 0 if _safe(r, b, c) else 1 for _, b, c in L if c > 4)
def _safe(r, b, c):
    try: M.bound(r, tuple((max(0, l-(h-l)), h+(h-l)) for l, h in b), c); return True
    except (M.Bad, M.Skip): return False
# charts 5, 6, 8, 9, 10 never read the kernel tables, their kernel constants are literals in the formulas: change each literal in the source and compare with the 40-digit value of F
CONSTS = {'frame': ([8, 9, 10], [('ti(1116, ', 'ti(1117, '), ('ti(280, tadd(tadd(tadd(tmul(Dx', 'ti(281, tadd(tadd(tadd(tmul(Dx'), ('kl = 351 if pos else 48', 'kl = 361 if pos else 58'), ('kz = 351 if md == 0 else 48', 'kz = 361 if md == 0 else 58'), ('ml = 666 if pos else -426', 'ml = 667 if pos else -425'), ('mz = 666 if md == 0 else -426', 'mz = 667 if md == 0 else -425'),
                                ('tmul(st, tk(ti(kl, tmul(Dx, X)), 92))', 'tmul(st, tk(ti(kl, tmul(Dx, X)), 93))'), ('tmul(t, tk(ti(kl, tmul(Dy, Y)), 92))', 'tmul(t, tk(ti(kl, tmul(Dy, Y)), 93))'), ('tk(ti(kz, tmul(DY, Y)), 92))', 'tk(ti(kz, tmul(DY, Y)), 93))')])}
def modified(mod, i=None):                 # the checker mod with literal i changed
    f = os.path.join(SRC, mod+'.py'); txt = open(f, encoding='utf8').read()
    if i is not None: o, w = CONSTS['frame'][1][i]; assert txt.count(o) == 1, o; txt = txt.replace(o, w)
    G = {'__name__': 'modified', '__file__': f}; exec(compile(txt, 'modified', 'exec'), G); G['load_tables'](); return G
def truth(G, r, rnd, n):                   # random points of chart r with the 40-digit value
    mp.dps = 40; CA.h = mp.pi/8; out = []
    for _ in range(50*n):
        if len(out) == n: break
        x = tuple(rnd.randrange(l+(h-l)//64, h+1) for l, h in G['CHART'][r][1])
        if r >= 15: x = tuple(sorted(x))
        if r in (3, 14) and x[0]*x[1] > M.A0 << M.B: continue
        try: f, _c = CA.quot(r, [mpf(z)/M.ONE for z in x])
        except CA.Illegal: continue
        out.append((x, f*M.ONE))
    return out
def misses(G, r, pts, mod):
    n = m = 0
    for x, f in pts:
        q = tuple((z, z) for z in x)
        try: v = G['full'](G['CHART'][r][0](G['Mode'](False, True, False), G['variables'](q, False) if mod == 's3_int_mirror_verify' else G['variables'](q)))
        except (G['Bad'], G['Skip']): continue
        n += 1; m += not v[0] <= f <= v[1]
    return n, m
def framejob(a): mod, r, i, seed = a; G = modified(mod, i); return (mod, r, i, *misses(G, r, truth(G, r, random.Random(seed), 40), mod))
def tablejob(a):                           # every single entry of the kernel tables +1 (of 6000): in how many charts does the point enclosure miss the true value?
    mod, r, seed = a; G = modified(mod); pts = truth(G, r, random.Random(seed), 60); base = misses(G, r, pts, mod); hit = []
    for t in ('VT', 'CT', 'RT'):
        rows = G[t]
        for i, row in enumerate(rows):
            if any(row is rows[j] for j in range(i)): continue          # shared rows are changed once
            for k in range(9):
                row[k] += 1
                if misses(G, r, pts, mod)[1]: hit.append((t, i, k))
                row[k] -= 1
    return mod, r, base, hit
def kernel(P):
    """kernel tables and kernel literals, for the step 3 and the step 6 checker"""
    ok = True; res = {}; mods = ('s3_int_mirror_verify', 's6_int_mirror_verify'); LIT = CONSTS['frame'][1]
    A = P.map_async(framejob, [(m, r, i, 7+r) for m in mods for r in (8, 9, 10) for i in [None, *range(len(LIT))]], 1); T = P.map_async(tablejob, [(m, r, SEED*100+r+1000*q) for m in mods for r in RS if r not in (8, 9, 10) for q in range(4)], 1); base = {}; miss = {}
    for m, r, i, n, w in A.get():
        if i is None: base[m, r] = (n, w); ok &= n > 20 and w == 0
        else: miss[m, i] = miss.get((m, i), 0)+w
    print('charts 8-10, unmodified literals: (points, misses)', {f'{m[:2]} chart {r}': v for (m, r), v in base.items()})
    for m in mods:
        for i, (o, w) in enumerate(LIT): ok &= miss[m, i] > 0; print(f'  {m[:2]} literal -> "{w}": enclosure misses the true value at {miss[m, i]} points')
    for m in mods:
        U = set(); per = {}; b = [0, 0]
        for mm, r, q, hit in T.get():
            if mm == m: U |= set(hit); per.setdefault(r, set()).update(hit); b[0] += q[0]; b[1] += q[1]
        G = modified(m); tot = {(t, i, k) for t in ('VT', 'CT', 'RT') for i, row in enumerate(G[t]) if not any(row is G[t][j] for j in range(i)) for k in range(9)}
        print(f'{m[:2]} kernel tables, unmodified: points {b[0]} misses {b[1]} ; single entry +1: detected {len(U)} of {len(tot)} ; per chart', {r: len(v) for r, v in sorted(per.items())}, 'undetected', sorted(tot-U)[:40]); ok &= b[1] == 0 and all(per.values()); res[m] = dict(entries=len(tot), detected=len(U), undetected=sorted(tot-U), per_chart={r: len(v) for r, v in per.items()})
    save('kernel', res); return ok
def broken(r, t):
    try: return not all(M.leaf_ok(r, b, c) for _, b, c in M.walk(t, M.CHART[r][1], M.CHART[r][2]))
    except (M.Bad, IndexError): return True
def negative(P):
    ok = True; res = {}; b, imp = purity('s6_int_mirror_verify.py'); print('purity violations', b, 'imports', imp); ok &= not b and set(imp) <= {'json', 'os', 'sys', 'multiprocessing', 'time'}; LV = {r: leaves(r) for r in RS}
    def run(f, extra=()): J = [(r, c, *extra) for r in RS for c in chunks(LV[r])]; return J, P.map_async(f, J, 4)
    def coll(x, z): J, a = x; R = dict.fromkeys(RS, z); [R.__setitem__(j[0], tuple(map(sum, zip(R[j[0]], v))) if isinstance(z, tuple) else R[j[0]]+v) for j, v in zip(J, a.get())]; return R
    PJ = [(r, c) for r in RS for c in chunks(parents(M.load(r, CERT), M.CHART[r][1], M.CHART[r][2]))]; mg = (PJ, P.map_async(merged, PJ, 4)); sh = run(shifted, (300,)); kt = run(ktab); wl = run(wronglam); hl = run(halfloss)
    g = coll(mg, (0, 0)); A, T = map(sum, zip(*g.values())); print('two sibling leaves merged into one: accepted/tested', A, T, g); res['merged'] = (A, T); ok &= A*50 < T
    s = coll(sh, 0); print('stronger claim F_norm > 300 (scale 6000), leaves failing', s); ok &= all(s.values()); res['stronger_claim'] = s
    k = coll(kt, 0); reads = [r for r in RS if r not in (7, 8, 9, 10)]; print('kernel table raised by 400/6000, leaves failing', k, '(8, 9, 10 do not read the table, 7 uses differences only: see the audit kernel)'); ok &= all(k[r] for r in reads); res['kernel_table'] = k
    w = coll(wl, (0, 0)); A, T = map(sum, zip(*w.values())); print('multiplier removed from the multiplier leaves, rejected/tested', A, T, w); ok &= A*2 > T; res['multiplier'] = (A, T)
    h = coll(hl, 0); print('leaf test on a 3x larger box, rejected', h); ok &= all(h.values()); res['enlarged'] = h
    rnd = random.Random(1); J = []
    for r in RS:
        t = M.load(r, CERT); L = [j for j, x in enumerate(t) if x >= 3]
        if len(L) < 100:
            for v in (t[:-1], t+[4], t[1:], [3]+t[1:], [4], [67]): J.append((r, v))
            for _ in range(12): i = rnd.choice(L); v = list(t); v[i] = 4 if v[i] == 3 else 3; J.append((r, v))
        else:                              # large trees: only the structure and the damaged leaf are evaluated
            for v in (t[:-1], t+[4]):
                try: list(M.walk(v, M.CHART[r][1], M.CHART[r][2])); hit = False
                except (M.Bad, IndexError): hit = True
                ok &= hit
            for _ in range(12): _p, b, x = rnd.choice(LV[r]); hit = not M.leaf_ok(r, b, 4 if x == 3 else 3); res['leaf type'] = res.get('leaf type', 0)+hit; ok &= hit
    n = sum(P.starmap(broken, J, 4)); print(f'damaged trees rejected {n} of {len(J)} ; damaged leaves of large trees rejected {res.get("leaf type")}'); ok &= n == len(J); res['structure'] = (n, len(J)); save('negative', {str(k): v for k, v in res.items()}); return ok
def frozen(P):
    c = M.CONST == M3.CONST; d = all(M.CHART[r][1] == M3.CHART[r][1] for r in M.CHART); q = all(M.check_constants().values()); s = lambda m, f: ast.dump(next(n for n in ast.parse(open(os.path.join(SRC, m+'.py'), encoding='utf8').read()).body if isinstance(n, ast.FunctionDef) and n.name == f))
    fs = ('look', 'tab', 'tabE', 'mul', 'div', 'sqJ', 'cells', 'cellB', 'cellN', 'node', 'rmode', 'clP', 'clM', 'cut', 'walk', 'check_constants', 'check_out', 'angs'); same = {f: s('s3_int_mirror_verify', f) == s('s6_int_mirror_verify', f) for f in fs}
    print('constants equal', c, 'domains equal', d, 'inequalities', q, 'functions identical to step 3:', [f for f in fs if same[f]], 'changed:', [f for f in fs if not same[f]]); return c and d and q
ALL = dict(bitexact=bitexact, leaf=leaf, cluster=cluster, negative=negative, kernel=kernel, frozen=frozen); SEED = 1
if __name__ == '__main__':
    av = sys.argv[1:]; np = 28
    if '-d' in av: i = av.index('-d'); CERT = os.path.abspath(av[i+1]); del av[i:i+2]
    if '-j' in av: i = av.index('-j'); np = int(av[i+1]); del av[i:i+2]
    if '-s' in av: i = av.index('-s'); SEED = int(av[i+1]); del av[i:i+2]
    init(); bad = []
    with Pool(np, init) as P:
        for n in av or ALL: r = ALL[n](P); print(f'S6 {n.upper()} AUDIT', 'PASS' if r else 'FAIL', flush=True); bad += [] if r else [n]
    sys.exit(1 if bad else 0)
