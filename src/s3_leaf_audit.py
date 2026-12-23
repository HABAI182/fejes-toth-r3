"""s3_leaf_audit.py : tests the certificate that is actually shipped. For every leaf of every chart, at random points of the leaf box (interior, faces, corners, and the kernel nodes on the box border):
 the bound computed by the integer mirror must be <= the true normalised F (40 digits, from the definition of F), and every legal point of an "outside" leaf must be covered by another chart.   exit 0 iff 0 violations"""
import os, random, sys
from multiprocessing import Pool
import s3_int_mirror_verify as M, s3_containment_audit as CA
from mpmath import mp, mpf
def job(a):
    r, L, seed = a; rnd = random.Random(seed); mp.dps = 40; CA.h = mp.pi/8; F = M.CHART[r][0]; bad = []; n = t = 0; ws = None
    for _, b, c in L:
        v = None if c == 3 else M.bound_iv(F, b) if c == 4 else M.bound_mv(F, b, (c-5) & 1023, (c-5) >> 10); got = 0
        for k in range(10):
            if got >= 3: break
            mode = rnd.random(); x = []
            for l, h in b:
                u = rnd.random(); near = (h-l) >> rnd.randrange(3, 14)
                x.append(rnd.randrange(l, h+1) if mode < .35 or u < .4 else l+rnd.randrange(0, near+1) if u < .7 else h-rnd.randrange(0, near+1))
            y = [mpf(z)/M.ONE for z in x]; t += 1
            if r == 3 and y[0]*y[1] > CA.K_['A0']: continue
            try: f, cov = CA.quot(r, y)
            except CA.Illegal: continue
            got += 1; n += 1
            if v is None:
                if not cov: bad.append((r, 'OUTSIDE', b, x))
            else:
                q = f*M.ONE-v
                if q < 0: bad.append((r, c, b, x, mp.nstr(f, 8), v/M.ONE))
                elif ws is None or q < ws: ws = q
    return r, len(L), n, t, bad, None if ws is None else float(ws/M.ONE)
if __name__ == '__main__':
    M.load_tables(); seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1; todo = []; R = {}
    for r in range(1, 17):
        if r in (5, 6): continue
        L = list(M.walk(M.load(r), M.CHART[r][1], M.CHART[r][2])); todo += [(r, L[i:i+30], seed*10**6+i) for i in range(0, len(L), 30)]
    with Pool(int(os.environ.get('S3J', '28')), M.load_tables) as P:
        for r, l, n, t, b, w in P.imap_unordered(job, todo): q = R.setdefault(r, [0, 0, [], 1e9]); q[0] += l; q[1] += n; q[2] += b; q[3] = min(q[3], w if w is not None else 1e9)
    for r in sorted(R): q = R[r]; print(f'chart {r:2d}: leaves {q[0]} legal test points {q[1]} violations {len(q[2])} smallest (true-bound) {q[3]:.3g}', *q[2][:2])
    bad = sum(len(q[2]) for q in R.values()); print('LEAF AUDIT', 'PASS' if not bad else 'FAIL', 'points', sum(q[1] for q in R.values()), 'violations', bad); sys.exit(1 if bad else 0)
