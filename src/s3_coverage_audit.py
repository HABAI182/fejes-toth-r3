"""s3_coverage_audit.py : boundary-weighted test of the coverage theorem (the proof is in step3_report.md): every legal triple 0<a<=b<=c<=4 (type +: c<=a+b, type -: a+b+c>=8) lies in the domain of a chart
AND is not in the part which that chart hands over to others.  Threshold values are hit exactly and at distances 1e-1..1e-11; also exact lattice points with every coordinate at a chart constant.  Negative controls: deleting a chart must open holes.
exit 0 iff no hole and all controls fire"""
import sys, numpy as np
from multiprocessing import Pool
from s3_int_mirror_verify import CONST, ONE
K = {k: v/ONE for k, v in CONST.items()}; h = np.pi/8; EPS = 2e-9
globals().update(K); S = lambda x: np.sin(h*x); Co = lambda x: np.cos(h*x)
def angle(o, p, q, sg):                        # half-angle formula, stable near degenerate triples
    o1 = np.where(sg > 0, o, 8-o); f = lambda x: np.maximum(S(np.clip(x, 0, 8)), 0); return 2*np.arctan2(np.sqrt(f((o1+p-q)/2)*f((o1+q-p)/2)), np.sqrt(f((p+q-o1)/2)*f((o1+p+q)/2)))/h
def cover(a, b, c, sg):
    P = sg > 0; A, B, C = angle(a, b, c, sg), angle(b, a, c, sg), angle(c, a, b, sg); le = lambda x, y: x <= y+EPS; ge = lambda x, y: x >= y-EPS; cov = {}
    big = (B, c, b); ext = lambda: 0
    # exterior: exactly the skip rules of EXT, negated (closed on the other side); root box
    skipx = (a <= A0) | (a >= 4-XF) | (b >= 4-R0) | (P & (C >= 8-W0)) | (~P & (a <= AL) & ((C >= 8-W0) | (B >= 8-W0))); cov['ext'] = ~skipx
    fr = ge(a, 4-XF); sx, sy, sz = S(4-a), S(4-b), S(4-c); cov['8'] = fr & P & (sz >= sx*sy-EPS); cov['9'] = fr & P & (sz <= sx*sy+EPS) & le(4-c, TAU*(4-a)*(4-b)); cov['10'] = fr & ~P
    av = np.where(P, a, 8-a); cov['7'] = ge(b, 4-R0) & ge(a, A7) & le(a, 4-XF) & ge(A, ALO) & le(A, 8-ALO) & ((av <= 4) == (A <= 4))
    flat = lambda w: le(w, W0) & ~((a <= A0-EPS) & (w >= W1+EPS))
    w = 8-C; q = 4-b; F = P & flat(w); cov['1'] = F & le(b, 4-Q0); cov['11'] = F & ge(b, 4-Q0) & le(q, a) & le(a, AMX); cov['12'] = F & le(q, Q0) & le(a, q)
    cov['2'] = np.zeros_like(P)
    for G, o in ((B, c), (C, b)): cov['2'] |= ~P & flat(8-G) & le(a, AL) & le(4-o, a)      # vertex between a and o=4-m a
    sm = P & le(a, A0) & ge(C, BLO) & le(C, 8-W1); s1 = (c-b)/a; to5 = (s1 <= S0) & (q <= Q0) & (a <= AC); to7 = (a >= A7) & (q <= R0); own = sm & ~to5 & ~to7
    cov['3'] = own & le(b, 4-Q0); cov['13'] = own & le(q, a) & ge(b, 4-Q0); cov['14'] = own & le(q, Q0) & le(a, q); cov['5'] = P & sm & to5
    cov['4'] = np.zeros_like(P); cov['6'] = np.zeros_like(P); dl = (8-b-c)/a
    for G, o, o2 in ((B, c, b), (C, b, c)): m4 = ~P & le(a, A0) & ge(G, 4) & le(G, 8-W1) & le(4-o, a); t6 = (dl <= S0) & (a <= AC); cov['4'] |= m4 & ~t6 & ~((a >= A7) & (4-b <= R0) & (4-c <= R0)); cov['6'] |= m4 & t6
    return cov, (A, B, C)
def sample(seed, n):
    g = np.random.default_rng(seed); U = lambda *s: g.random(s); thr = np.array([A0, AC, A7, R0, AL, AMX, 4-XF, 4-R0, 4-Q0, 4, 1, 2, 3, 0, W0, W1])
    near = lambda c: c+(U(*c.shape)-.5)*10.0**(-1-10*U(*c.shape))*(U(*c.shape) > .1); s = np.where(U(3, n) < .45, 4*U(3, n), near(thr[g.integers(0, len(thr), (3, n))])); s = np.where(U(3, n) < .1, s*10.0**(-6*U(3, n)), s); s = np.clip(s, 1e-9, 4); s.sort(axis=0); sg = np.where(U(n) < .5, 1, -1)
    ang = np.where(U(n) < .7, near(np.array([8-W0, 8-W1, BLO, 4, ALO, 8-ALO, 8])[g.integers(0, 7, n)]), 8*U(n)); ang = np.clip(ang, 0, 8); p, q = s[0], s[g.integers(1, 3)]
    x = 2*np.arcsin(np.sqrt(np.clip(S((p-q)/2)**2+S(p)*S(q)*np.sin(h*ang/2)**2, 0, 1)))/h; third = np.where(sg > 0, x, 8-x); m = (U(n) < .55) & (third <= 4) & (third > 1e-9); o = np.where(m, third, s[2] if q is s[1] else s[1]); s = np.stack([p, q, o]); s.sort(axis=0)
    m = U(n) < .15; e = s[1]+s[0]*np.where(U(n) < .5, near(np.full(n, S0)), U(n)); s[2] = np.where(m & (sg > 0) & (e <= 4), np.maximum(e, s[1]), s[2]); return s, sg
def job(a):
    seed, omit = a; s, sg = sample(seed, 500000) if seed >= 0 else lattice(); a, b, c = s; leg = np.where(sg > 0, c <= a+b, a+b+c >= 8); cov, ang = cover(a, b, c, sg); al = np.logical_or.reduce([v for k, v in cov.items() if k not in omit]); hole = leg & ~al; i = np.flatnonzero(hole)[:2]
    return int(leg.sum()), int(hole.sum()), {k: int((leg & v).sum()) for k, v in cov.items()}, [(int(sg[j]), *(float(x[j]) for x in (a, b, c, *ang))) for j in i]
def lattice():
    v = np.unique(np.array([1e-6, 1/64, *K.values(), 4-XF, 4-R0, 4-Q0, 4-AC, 4, 1, 2, 3, *np.arange(1, 65)/16])); v = v[(v > 0) & (v <= 4)]; a, b, c = np.meshgrid(v, v, v, indexing='ij'); m = (a <= b) & (b <= c); s = np.stack([a[m], b[m], c[m]]); n = s.shape[1]; return np.concatenate([s, s], 1), np.concatenate([np.ones(n, int), -np.ones(n, int)])
if __name__ == '__main__':
    ch = ['ext']+[str(i) for i in range(1, 15)]
    with Pool(16) as P: R = P.map(job, [(s, ()) for s in range(-1, 48)], 1); Z = P.map(job, [(s, (c,)) for c in ch for s in (0, 1)], 1)
    H = sum(r[1] for r in R); print('legal triples', sum(r[0] for r in R), 'holes', H, 'hits', {k: sum(r[2][k] for r in R) for k in ch}); [print('   hole', x) for r in R for x in r[3][:1]][:5]
    ctl = {c: Z[2*i][1]+Z[2*i+1][1] for i, c in enumerate(ch)}; print('holes after deleting one chart:', ctl); ok = H == 0 and all(ctl.values()); print('COVERAGE AUDIT', 'PASS' if ok else 'FAIL'); sys.exit(0 if ok else 1)
