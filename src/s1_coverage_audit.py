"""s1_coverage_audit.py : every feasible triple discarded by the exterior search must lie in the domain of a shell chart, for the author's radii, Channel H's halved radii
(only the exterior was run by H there; charts are the author's) and the compressed radii.  Random triples concentrated on all thresholds (1e-1..1e-11).  The written proof is in the report.
exit 0 iff no hole"""
import sys, numpy as np
from multiprocessing import Pool
HP = np.pi / 2; h = np.pi / 8; EPS = 1e-9   # EPS: float noise allowance on closed chart borders (neighbouring charts overlap or share the border)
AUTH = dict(w0=.38, w1=.38, a0=.1, ac=.1, al=1.2, r0=.04, s0=.14, q0=.14, xf=.4); COMP = dict(w0=.6, w1=.36, a0=.27, ac=.13, al=1.2, r0=.05, s0=.14, q0=.13, xf=.5)
def angles(s, sg):
    o = []
    for i in range(3):
        p, q = s[(i + 1) % 3], s[(i + 2) % 3]; a1 = np.where(sg > 0, s[i], np.pi - s[i]); f = lambda x: np.sin(np.maximum(x, 0))
        o.append(2 * np.arctan2(np.sqrt(f((a1 + p - q) / 2) * f((a1 + q - p) / 2)), np.sqrt(f((p + q - a1) / 2) * np.maximum(np.sin((a1 + p + q) / 2), 0))))
    return o
def job(arg):
    name, k, seed, *omit = arg; g = np.random.default_rng(seed); n = 400000; U = lambda *s: g.random(s); L = HP - k['xf'] * h; qup = HP - k['q0'] * .999
    amx = np.arctan(np.tan(k['q0']) / np.cos(k['w0'])); alo = .99 * 2 * np.arcsin(np.sqrt(np.sin(k['ac'] / 2)**2 - np.sin(k['r0'])**2))
    thr = np.array([k['a0'], k['ac'], amx, k['al'], qup, L, HP - k['r0'], HP - k['q0'], HP, h, 2 * h, 3 * h, 0, k['w0'], k['r0']])
    near = lambda c: c + (U(*c.shape) - .5) * 10.0**(-1 - 10 * U(*c.shape))
    s = np.where(U(3, n) < .5, HP * U(3, n), near(thr[g.integers(0, len(thr), (3, n))])); s = np.clip(s, 1e-9, HP); s.sort(axis=0); sg = np.where(U(n) < .5, 1, -1)
    m = U(n) < .5; ws = np.array([k['w0'], k['w1']])[g.integers(0, 2, n)]; w = np.abs(np.where(U(n) < .6, near(ws), 1.2 * 10.0**(-8 * U(n)))); x = 2 * np.arcsin(np.sqrt(np.clip(np.sin((s[0] - s[1]) / 2)**2 + np.sin(s[0]) * np.sin(s[1]) * np.cos(w / 2)**2, 0, 1)))
    third = np.where(sg > 0, x, np.pi - x); good = third <= HP; s[2] = np.where(m & good, np.clip(third, 1e-9, HP), s[2]); s.sort(axis=0)
    a, b, c = s; leg = np.where(sg > 0, c <= a + b, a + b + c >= np.pi); A, B, C = angles(s, sg); inn = lambda x, l, u: (x >= l - EPS) & (x <= u + EPS)
    P = sg > 0; drop = (a <= k['a0']) | (a >= L) | (b >= HP - k['r0']) | (P & (C >= np.pi - k['w0'])) | (~P & (a <= k['al']) & ((C >= np.pi - k['w0']) | (B >= np.pi - k['w0'])))
    cov = {}; cov['8-10'] = a >= L - EPS; cov['7'] = (b >= HP - k['r0'] - EPS) & inn(a, k['ac'], L) & inn(A, alo, np.pi - alo)
    q = HP - b; w = np.pi - C; fl = P & (w <= k['w0'] + EPS) & ((a > k['a0'] - EPS) | (w <= k['w1'] + EPS)); cov['1'] = fl & (b <= qup + EPS); cov['11'] = fl & (a <= amx + EPS) & (q <= a + EPS); cov['12'] = fl & (q <= k['q0'] + EPS) & (a <= q + EPS)
    sm = P & (a <= k['a0'] + EPS) & inn(C, 1.0, np.pi - k['w1']); sl = (c - b) / a; e5 = (sl <= k['s0']) & (q <= k['q0']) & (a <= k['ac']); e7 = (a >= k['ac']) & (q <= k['r0']); ex = e5 | e7
    cov['5'] = sm & e5; cov['3'] = sm & ~ex & (b <= qup + EPS); cov['13'] = sm & ~ex & (q <= a + EPS); cov['14'] = sm & ~ex & (q <= k['q0'] + EPS) & (a <= q + EPS)
    for c1, b1, G in ((c, b, B), (b, c, C)):
        w = np.pi - G; mm = (HP - c1) / np.maximum(a, 1e-300); ok = inn(mm, 0, 1); cov['2'] = cov.get('2', False) | (~P & (w <= k['w0'] + EPS) & ((a > k['a0'] - EPS) | (w <= k['w1'] + EPS)) & (a <= k['al'] + EPS) & ok)
        s4 = ~P & (a <= k['a0'] + EPS) & ok & inn(G, HP, np.pi - k['w1']); dl = (np.pi - b1 - c1) / a; f6 = (dl <= k['s0']) & (a <= k['ac']); f7 = (a >= k['ac']) & (b >= HP - k['r0']); cov['6'] = cov.get('6', False) | (s4 & f6); cov['4'] = cov.get('4', False) | (s4 & ~f6 & ~f7)
    allc = np.logical_or.reduce([np.broadcast_to(v, a.shape) for r, v in cov.items() if r not in omit]); hole = leg & drop & ~allc; i = np.flatnonzero(hole)[:2]
    return name, int(leg.sum()), int((leg & ~drop).sum()), int(hole.sum()), {r: int((leg & drop & v).sum()) for r, v in cov.items()}, [(int(sg[j]), *map(float, (a[j], b[j], c[j], A[j], B[j], C[j]))) for j in i]
if __name__ == '__main__':
    bad = 0
    with Pool(16) as P: R = P.map(job, [(n, k, s) for n, k in (('author', AUTH), ('compressed', COMP)) for s in range(24)], 1)
    for n in ('author', 'compressed'):
        S = [x for x in R if x[0] == n]; H = sum(x[3] for x in S); bad += H; hits = {r: sum(x[4][r] for x in S) for r in S[0][4]}; print(n, 'legal', sum(x[1] for x in S), 'exterior', sum(x[2] for x in S), 'HOLES', H, 'chart hits', hits, [x[5] for x in S if x[5]][:3])
    # negative control: deleting any single chart must open holes (so the test has the power to see a missing chart)
    with Pool(12) as P: Z = P.map(job, [('omit', AUTH, s, r) for r in R[0][4] for s in range(2)], 1)
    ctl = {r: sum(z[3] for z in Z[2 * i:2 * i + 2]) for i, r in enumerate(R[0][4])}; print('holes when one chart is deleted:', ctl); bad += any(v == 0 for v in ctl.values())
    print('COVERAGE AUDIT', 'PASS' if not bad else 'FAIL'); sys.exit(1 if bad else 0)
