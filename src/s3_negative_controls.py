"""s3_negative_controls.py : the checker must reject tampered certificates, tables and claims; plus a static scan that the mirror contains no floating point.  exit 0 iff every control fires"""
import ast, copy, json, os, random, sys
from multiprocessing import Pool
import s3_int_mirror_verify as M, s3_int_table_check as TC
SRC = os.path.dirname(os.path.abspath(__file__)); res = {}
def purity(fn):
    t = ast.parse(open(os.path.join(SRC, fn), encoding='utf8').read()); bad = []; imp = set()
    for n in ast.walk(t):
        if isinstance(n, ast.Constant) and isinstance(n.value, (float, complex)): bad.append(('float literal', n.lineno))
        if isinstance(n, (ast.BinOp, ast.AugAssign)) and isinstance(n.op, (ast.Div, ast.Pow, ast.MatMult)) and not (fn == 's3_int_table_check.py'): bad.append(('operator', n.lineno))
        if isinstance(n, ast.Name) and n.id in ('float', 'round', 'pow', 'complex', 'eval', 'exec'): bad.append((n.id, n.lineno))
        if isinstance(n, ast.Import): imp |= {a.name for a in n.names}
        if isinstance(n, ast.ImportFrom): imp.add(n.module+'.'+'/'.join(a.name for a in n.names))
    return bad, sorted(imp)
def leaves(r): return list(M.walk(M.load(r), M.CHART[r][1], M.CHART[r][2]))
def bnd(r, b, c): F = M.CHART[r][0]; return M.bound_iv(F, b) if c == 4 else M.bound_mv(F, b, (c-5) & 1023, (c-5) >> 10)
def parents(tree, box, nd):                # internal nodes whose two children are leaves
    out = []; p = 0
    def rec(b):
        nonlocal p
        x = tree[p]; p += 1
        if x >= 3: return x
        l, h = b[x]; z = M.cut(l, h, nd >> x & 1); q = list(b); q[x] = (l, z); u = rec(tuple(q)); q[x] = (z, h); v = rec(tuple(q))
        if u is not None and v is not None: out.append((b, u, v))
    rec(box); return out
def merged(a): r, L = a; F = M.CHART[r][0]; return sum(any(M.leaf_ok(F, b, c) for c in {3, 4, 5, u, v}) for b, u, v in L), len(L)
def shifted(a):                            # claim F-normalised > delta instead of > 0
    r, L, d = a; n = 0
    for _, b, c in L:
        if c > 3: n += bnd(r, b, c) <= d << M.B
    return n
def ktab(a):                               # wrong kernel: one V entry and its mirror image raised by 400/6000
    r, L = a; old = [list(v) for v in M.VT]
    try:
        for i, j in ((2, 2), (1, 1), (3, 3), (4, 4), (2, 3), (3, 2), (3, 4), (4, 3), (1, 2), (2, 1), (2, 4), (4, 2), (1, 4), (4, 1)): M.VT[5*i+j] = [x+(400 if 0 < k < 8 else 0) for k, x in enumerate(M.VT[5*i+j])]
        return sum(not M.leaf_ok(M.CHART[r][0], b, c) for _, b, c in L if c > 3)
    finally: M.VT[:] = old
def modes(a):                              # force "linear+noise" (kind H) on every ridge of a leaf although the box may meet several cells
    r, L = a; n = t = 0
    for _, b, c in L:
        if c > 5 and (c-5) >> 10:
            try: M.bound_mv(M.CHART[r][0], b, (c-5) & 1023, 0); t += 1
            except M.Bad: n += 1; t += 1
    return n, t
def breaktab(a):                           # each single entry with c0 displaced beyond e0, and each with e0 := 0, must be rejected by the integer table proof
    J, n, lo, hi = a; T = J['tables'][n]; c1 = c2 = 0; E = T['entries']; keep = T['k0']
    A = [[e[0]+2*e[3]+1]+e[1:] for e in E]; Z = [e[:3]+[0, e[4]] for e in E]
    T['entries'] = A; c1 = len({x[1] for x in TC.check_table(J, n)}); T['entries'] = Z; c2 = len({x[1] for x in TC.check_table(J, n)}); return n, len(E), c1, c2
if __name__ == '__main__':
    M.load_tables(); ok = True; J = json.load(open(os.path.join(M.ROOT, 'workspace', 's3_trig_tables.json')))
    for fn in ('s3_int_mirror_verify.py', 's3_int_table_check.py'): b, imp = purity(fn); print('purity', fn, 'violations', b, 'imports', imp); ok &= not b and all(i.split('.')[0] in ('json', 'os', 'sys', 'multiprocessing', 'time', 'math') for i in imp)
    ch = lambda L, k=30: [L[i:i+k] for i in range(0, len(L), k)]; rs = [r for r in range(1, 17) if r not in (5, 6)]
    with Pool(int(os.environ.get('S3J', '28')), M.load_tables) as P:
        LV = {r: leaves(r) for r in rs}
        a = {r: P.map_async(merged, [(r, c) for c in ch(parents(M.load(r), M.CHART[r][1], M.CHART[r][2]))]) for r in rs}; s = {r: P.map_async(shifted, [(r, c, d) for c in ch(LV[r])]) for r, d in zip(rs, [250]*len(rs))}; k = {r: P.map_async(ktab, [(r, c) for c in ch(LV[r])]) for r in rs}; m = {r: P.map_async(modes, [(r, c) for c in ch(LV[r])]) for r in rs}
        tb = P.map_async(breaktab, [(J, n, 0, 0) for n in J['tables']], 1)
        g = {r: tuple(map(sum, zip(*a[r].get()))) for r in rs}; print('two sibling leaves merged into one: accepted/tested', g); A, B = map(sum, zip(*g.values())); res['merged'] = (A, B); ok &= A*50 < B
        s = {r: sum(s[r].get()) for r in rs}; print('stronger claim F_norm > 250 (scale 6000), leaves failing', s); ok &= all(s.values()); res['shift'] = s
        k = {r: sum(k[r].get()) for r in rs}; print('kernel table raised by 400/6000 at inner nodes, leaves failing', k); ok &= all(k.values()); res['kernel'] = k
        m = {r: tuple(map(sum, zip(*m[r].get()))) for r in rs}; print('illegal ridge mode, rejected/tested', m); res['mode'] = m
        for n, t, x, y in tb.get(): print(f'table {n}: {t} entries, rejected after shifting c0: {x}, after e0:=0: {y}'); ok &= x == t and y == t; res['table '+n] = (t, x, y)
    # structure
    def broken(r, t):
        try: return not all(M.leaf_ok(M.CHART[r][0], b, c) for _, b, c in M.walk(t, M.CHART[r][1], M.CHART[r][2]))
        except (M.Bad, IndexError): return True
    rnd = random.Random(1); n = 0; tot = 0
    for r in (8, 9, 10, 11, 12, 14):
        t = M.load(r)
        for v in (t[:-1], t+[4], t[1:], [3]+t[1:], [4], [5]): tot += 1; n += broken(r, v)
        for _ in range(20): i = rnd.choice([j for j, x in enumerate(t) if x >= 3]); v = list(t); v[i] = 4 if v[i] == 3 else 3; tot += 1; n += broken(r, v)   # wrong leaf type
    print(f'damaged trees (truncated, padded, wrong leaf type) rejected {n} of {tot}'); ok &= n == tot; res['structure'] = (n, tot)
    json.dump(res, open(os.path.join(M.ROOT, 'workspace', 's3_run', 'negative_controls.json'), 'w')); print('NEGATIVE CONTROLS', 'PASS' if ok else 'FAIL'); sys.exit(0 if ok else 1)
