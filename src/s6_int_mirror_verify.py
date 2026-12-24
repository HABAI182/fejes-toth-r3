"""s6_int_mirror_verify.py : pure-integer checker of the step 6 box certificates.  Standard library only, only int arithmetic (+ - * // >> << min max comparisons), no float anywhere.
This file is the reference for the Lean checker.  It is s3_int_mirror_verify.py (same tables, constants, chart domains and interval arithmetic) with a stronger leaf test.
A number x is represented by the integer x*2^28 ; an interval is a pair (l,h) ; h=pi/8 is the unit of all sides and angles ("cells").

certificate = prefix list of codes along the box tree of a chart:
   0,1,2  split coordinate 0,1,2 (at the next integer if the coordinate is in the node mask of the chart and contains one in its interior, else at the midpoint)
   3      nothing to prove on the box: every legal point of it is covered by another chart        (check_out, as in step 3)
   4      interval evaluation of the normalised F is > 0                                            (bound_iv, as in step 3)
   5+n    centred bound is > 0 ; n=cc+125(mo+2(lam+8(sel+2(fl+1024 fz))))                             (bound_c)
          cc=f0+5 f1+25 f2: centre c_i=l_i+(h_i-l_i) f_i/4 ; mo: which factor of a product is taken at the centre ; fl, fz: ridge modes as in step 3 ;
          lam>0: multiplier k=125*2^lam. Proved is F-k g>0 where g>=0 at every legal point the chart is responsible for (4-c, 4-b or 8-W0-angle, scaled)
What is new against step 3:
   terms carry (s, n, g, z): S(x) in s and N(x) in n on the box X, S(y) in z for y in Y, S(x)-S(y)=sum q_i (x_i-y_i) with q_i in g_i for x in X, y in Y.  Y={c} (one pass gives value and slopes), or Y=X (then z=s) ;
   the box of a centred bound is first intersected with the obvious necessary conditions (clip) ; multipliers ; sine-law slopes of the angles in the exterior ; the term -2(a+b-4)^+/(a w) of the flat charts has slopes
usage: s6_int_mirror_verify.py [-j procs] [-d certificate directory] [charts...]      exit 0 iff everything is verified"""
import json, os, sys
B = 28; ONE = 1 << B; LIM = 1 << 62; ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
dy = lambda n, k: n << (B-k)
CONST = dict(A0=dy(13, 4), AC=dy(13, 5), A7=dy(3, 3), W0=dy(3, 1), W1=dy(31, 5), R0=dy(1, 3), S0=dy(9, 6), Q0=dy(11, 5), XF=dy(1, 1), AL=dy(3, 0), BLO=dy(21, 3), ALO=dy(17, 6), AMX=dy(27, 6), TAU=dy(13, 5))
A0, AC, A7, W0, W1, R0, S0, Q0, XF, AL, BLO, ALO, AMX, TAU = CONST.values()
class Bad(Exception): pass       # some side condition fails: the leaf is rejected
class Skip(Exception): pass      # "nothing to prove here" has been established
class Mode:                      # grad: propagate slopes ; nv: plain interval evaluation ; chk: coverage tests ; fl, fz: ridge modes ; ctr: Y is a point ; k, sel: multiplier
    __slots__ = ('grad', 'nv', 'chk', 'fl', 'fz', 'ctr', 'k', 'sel')
    def __init__(s, grad, nv, chk, fl=0, fz=0, ctr=False, k=0, sel=0): s.grad, s.nv, s.chk, s.fl, s.fz, s.ctr, s.k, s.sel = grad, nv, chk, fl, fz, ctr, k, sel
class Order: mo = 0              # product order of the current leaf (an argument of the leaf test, kept here to keep the formulas short)
# ---------------------------------------------------------------- tables (proved in s3_int_table_check.py)
SIN, COS, SNC, VRC, ATQ, ASQ, SQT = range(7); TNAMES = ('SIN', 'COS', 'SNC', 'VRC', 'ATQ', 'ASQ', 'SQT')
class Tab: pass
TB = Tab()
def load_tables(path=None):
    J = json.load(open(path or os.path.join(ROOT, 'workspace', 's3_trig_tables.json'))); assert J['B'] == B
    TB.t = [(J['tables'][n]['k0'], J['tables'][n]['sh'], [tuple(e) for e in J['tables'][n]['entries']]) for n in TNAMES]
    TB.turn = {TNAMES.index(n): (t['ka'], t['kb'], t['min']) for n, t in J['turn'].items()}; TB.H = tuple(J['H']); TB.IH = tuple(J['IH']); return J
# ---------------------------------------------------------------- integer intervals
def mc(a, b): return -((-a*b) >> B)
def mul(a, b):
    al, ah = a; bl, bh = b
    if al >= 0:
        if bl >= 0: return al*bl >> B, -((-ah*bh) >> B)
        if bh <= 0: return ah*bl >> B, -((-al*bh) >> B)
        return ah*bl >> B, -((-ah*bh) >> B)
    if ah <= 0:
        if bl >= 0: return al*bh >> B, -((-ah*bl) >> B)
        if bh <= 0: return ah*bh >> B, -((-al*bl) >> B)
        return al*bh >> B, -((-al*bl) >> B)
    if bl >= 0: return al*bh >> B, -((-ah*bh) >> B)
    if bh <= 0: return ah*bl >> B, -((-al*bl) >> B)
    return min(al*bh, ah*bl) >> B, -((-max(al*bl, ah*bh)) >> B)
def div(a, b):
    al, ah = a; bl, bh = b
    if bl <= 0: raise Bad
    return (al << B)//(bh if al >= 0 else bl), -((-ah << B)//(bl if ah >= 0 else bh))
def add(a, b): return a[0]+b[0], a[1]+b[1]
def sub(a, b): return a[0]-b[1], a[1]-b[0]
def neg(a): return -a[1], -a[0]
def kI(k, a): return (k*a[0], k*a[1]) if k >= 0 else (k*a[1], k*a[0])
def hull(a, b): return min(a[0], b[0]), max(a[1], b[1])
def hf(a): return a[0] >> 1, -((-a[1]) >> 1)
def sqJ(a):
    l, h = a
    if l >= 0: return l*l >> B, -((-h*h) >> B)
    if h <= 0: return h*h >> B, -((-l*l) >> B)
    m = max(-l, h); return 0, -((-m*m) >> B)
def mag(a): return max(-a[0], a[1])
def I(k): return k << B, k << B
Z0 = (0, 0); U1 = (ONE, ONE)
# ---------------------------------------------------------------- table look-up: 2 multiplications give bounds of f and f' at a point
def look(t, x):
    k0, sh, E = TB.t[t]; s = B-sh; k = x >> s
    if k < k0 or k-k0 >= len(E): raise Bad
    c0, c1, c2, e0, e1 = E[k-k0]; d = x-((2*k+1) << (s-1)); p = c2*d >> B; v = c0+((c1+p)*d >> B); g = c1+2*p
    return v-e0, v+e0, g-e1, g+e1, k
def tab(t, x):          # (f, f') on an interval. SIN rises up to 4 and falls after it, the others are monotone; f' is monotone outside [ka,kb)
    a = look(t, x[0]); b = a if x[1] == x[0] else look(t, x[1]); vl, vh, gl, gh = min(a[0], b[0]), max(a[1], b[1]), min(a[2], b[2]), max(a[3], b[3])
    if t == SIN and a[4] < 256 <= b[4]: vh = ONE
    if t in TB.turn:
        ka, kb, m = TB.turn[t]
        if a[4] < kb and b[4] >= ka: gl = m
    return (vl, vh), (gl, gh)
def tabE(t, x):         # even functions
    if x[0] >= 0: return tab(t, x)
    if x[1] <= 0: v, g = tab(t, neg(x)); return v, neg(g)
    v, g = tab(t, (0, max(-x[0], x[1]))); m = mag(g); return v, (-m, m)
def sqp(x):             # sqrt at a point x>0 : sqrt x = 2^-k sqrt(4^k x)
    k = 0
    while x < ONE >> 2: x <<= 2; k += 1
    a, b, c, d, _ = look(SQT, x); return a >> k, -((-b) >> k), c << k, d << k
def sqT(x):
    l, h = max(x[0], 0), max(x[1], 0); a = sqp(l) if l > 0 else (0, 0, 0, LIM); b = a if h == l else sqp(h); return (a[0], b[1]), (b[2], a[3])
def quo(y, x):          # atan(y/x) in cells, 0<=y<=x
    zl, zh = (y << B)//x, -((-y << B)//x); a = look(ATQ, zl); b = a if zh == zl else look(ATQ, zh); return zl*b[0] >> B, mc(zh, a[1])
def ang1(y, x):
    if y <= 0: return (0, 0) if x > 0 else (0, 4*ONE)
    if y <= x: return quo(y, x)
    r = quo(x, y); return 4*ONE-r[1], 4*ONE-r[0]
def ang2J(y, x):        # angle in [0,8] of the points (x,y), y>=0
    yl, yh = max(y[0], 0), max(y[1], 0); xl, xh = x
    if yl == 0 and xl <= 0 <= xh: return 0, 8*ONE
    return ang1(yl, xh)[0] if xh >= 0 else 8*ONE-ang1(yh, -xh)[1], ang1(yh, xl)[1] if xl >= 0 else 8*ONE-ang1(yl, -xl)[0]
# ---------------------------------------------------------------- terms: (s, n, g, z), see above. n, g_i may be None (=0). Four slope slots: a kernel site has up to 4 local variables
N3 = (None, None, None, None)
def cst(v): return v, None, N3, v
def C(k): return cst((k << B, k << B))
def noise(n): return Z0, n, N3, Z0
def full(a): return a[0] if a[1] is None else add(a[0], a[1])
def oadd(p, q): return q if p is None else p if q is None else (p[0]+q[0], p[1]+q[1])
def omul(p, v): return None if p is None else mul(p, v)
def tadd(a, b): g, k = a[2], b[2]; return add(a[0], b[0]), oadd(a[1], b[1]), tuple(map(oadd, g, k)), add(a[3], b[3])
def tneg(a): return neg(a[0]), None if a[1] is None else neg(a[1]), tuple(None if q is None else neg(q) for q in a[2]), neg(a[3])
def tsub(a, b): return tadd(a, tneg(b))
def tk(a, k): k <<= B; return (a[0][0]+k, a[0][1]+k), a[1], a[2], (a[3][0]+k, a[3][1]+k)        # a + integer
def krs(k, a): return tk(tneg(a), k)                                   # integer - a
def tmul(a, b):                                                        # x y-cx cy = (x-cx) cy+x (y-cy)  or  (x-cx) y+cx (y-cy)
    s, n, g, y = a; t, m, k, w = b; r = None; p, q = (t, y) if Order.mo else (w, s)
    if m is not None: r = mul(s, m)
    if n is not None: r = oadd(r, mul(n, full(b)))
    return mul(s, t), r, tuple(oadd(omul(u, p), None if v is None else mul(q, v)) for u, v in zip(g, k)), mul(y, w)
def tdiv(a, b):                                                        # x/y-cx/cy = ((x-cx)-(cx/cy)(y-cy))/y
    s, n, g, y = a; t, m, k, w = b
    if m is not None: raise Bad
    q = div(s, t); z = div(y, w); return q, None if n is None else div(n, t), tuple(None if u is None and v is None else div(oadd(u, None if v is None else neg(mul(z, v))), t) for u, v in zip(g, k)), z
def ti(k, a): return kI(k, a[0]), None if a[1] is None else kI(k, a[1]), tuple(None if q is None else kI(k, q) for q in a[2]), kI(k, a[3])   # integer * a
def thull(a, b):                                                       # only for Y=X or without slopes
    n = None if a[1] is None and b[1] is None else hull(a[1] or Z0, b[1] or Z0); s = hull(a[0], b[0])
    return s, n, tuple(None if p is None and q is None else hull(p or Z0, q or Z0) for p, q in zip(a[2], b[2])), s
def ch(a, v, z, d):                                                    # f(a): v f on X, z f on Y, d slopes of f between Y and X
    if a[1] is not None: raise Bad
    return v, None, tuple(None if q is None else mul(d, q) for q in a[2]), z
def fn(t, a): v, d = tab(t, a[0]); return ch(a, v, v if a[3] == a[0] else tab(t, a[3])[0], d)
def fe(t, a): v, d = tabE(t, a[0]); return ch(a, v, v if a[3] == a[0] else tabE(t, a[3])[0], d)
def tsqrt(a):                                                          # sqrt x-sqrt y = (x-y)/(sqrt x+sqrt y)
    v = sqT(a[0])[0]
    if a[2] == N3: return ch(a, v, v, Z0)
    if a[0][0] <= 0: raise Bad
    z = sqT(a[3])[0]; return ch(a, v, z, div(U1, add(v, z)))
def tsq(a): return ch(a, sqJ(a[0]), sqJ(a[3]), add(a[0], a[3]))
def cp(v, l, h): return max(v[0], l), min(v[1], h)
def cap(a, l, h): return cp(a[0], l, h), a[1], a[2], cp(a[3], l, h)
def ang2T(y, x):
    v = ang2J(y[0], x[0])
    if y[2] == N3 and x[2] == N3: return cst(v)
    q = div(TB.IH, add(sqJ(x[0]), sqJ(y[0]))); p1, p2 = mul(x[0], q), mul(y[0], q)
    return v, None, tuple(oadd(None if u is None else mul(p1, u), None if w is None else neg(mul(p2, w))) for u, w in zip(y[2], x[2])), ang2J(y[3], x[3])
def hz(g): return None if g is None else (min(g[0], 0), max(g[1], 0))
def m0(v): return min(v[0], 0), min(v[1], 0)
def min0(p): return (p[0][0], min(p[0][1], 0)), p[1], tuple(map(hz, p[2])), m0(p[3])
def max0(p):
    if p[0][0] >= 0: return p
    if p[0][1] <= 0: return cst(Z0)
    return (0, p[0][1]), p[1], tuple(map(hz, p[2])), (max(p[3][0], 0), max(p[3][1], 0))
# ratios that may be infinite on X: (term, inf, z) ; if inf only the lower end of the term is meaningful ; z: the ratio on Y, None if infinite there too
def fin(a): return a, False, a[3]
def rdiv(a, b):         # a, b >= 0
    if b[0][0] > 0: return fin(tdiv(a, b))
    l = a[0][0]; return cst((0 if l <= 0 else (l << B)//b[0][1] if b[0][1] > 0 else LIM, LIM)), True, div(a[3], b[3]) if b[3][0] > 0 else None
def radd(r, b):
    a, inf, z = r
    if not inf: return fin(tadd(a, b))
    return cst((a[0][0]+b[0][0] if a[0][0] < LIM else LIM, LIM)), True, None if z is None else add(z, b[3])
# a kernel site met by several cells: there the slopes are formed for every pair of points (Y=X) in local variables u_j (= the arguments), then the chain rule ; z is a second evaluation on Y
def one(v, n): a = 0 if v[0] < 0 else min(n-1, v[0] >> B); b = n-1 if v[1] >= n << B else -((-v[1]) >> B)-1; return max(a, b) == a       # v meets one open cell
def site(M, single, args, rq, f):          # f(M, args, rq)
    if not M.ctr or single: return f(M, args, rq)
    A = args+([rq[0]] if rq else []); L = [cst(a[0]) if a[2] == N3 else (a[0], None, tuple(U1 if i == j else None for i in range(4)), a[0]) for j, a in enumerate(A)]; P = [cst(a[3]) for a in A]; m = len(args); rl = rp = None
    if rq: rl = (L[m], rq[1], None); rp = rq[:2]+(None,) if rq[1] and rq[2] is None else (cst(rq[2]), False, rq[2])
    r = f(Mode(True, False, False, M.fl, M.fz), L[:m], rl); v = f(Mode(False, False, False, M.fl, M.fz), P[:m], rp); g = [None]*4
    for q, a in zip(r[2], A):
        if q is not None: g = [oadd(u, None if w is None else mul(q, w)) for u, w in zip(g, a[2])]
    g = tuple(g); return r[0], r[1], g, r[0] if g == N3 else v[0]
# ---------------------------------------------------------------- the kernel table (numerators over 6000), rows V_ij, C_IJ, R_IJ, columns 0..8
_V = {(0, 0): [2000]*9, (0, 1): [1202]*9, (0, 2): [500]*9, (0, 3): [-202]*9, (0, 4): [-1000]*9, (1, 1): [2096, 1842, 1392, 852, 462, 306, 384, 516, 596], (1, 2): [1202, 1080, 762, 372, 53, -126, -161, -124, -106],
      (1, 3): [500, 440, 217, -60, -356, -606, -791, -886, -1000], (1, 4): [-106, -246, -601, -956, -1096, -956, -601, -246, -106], (2, 2): [2000, 1548, 1110, 420, -250, -641, -860, -827, -1000],
      (2, 3): [1106, 845, 411, -95, -553, -593, -512, -359, -202], (2, 4): [500, 221, -250, -721, -1000, -721, -250, 221, 500], (3, 3): [1904, 1372, 690, -82, -750, -628, -318, 46, 404],
      (3, 4): [1106, 688, 101, -486, -904, -486, 101, 688, 1106], (4, 4): [2000, 1442, 500, -442, -1000, -442, 500, 1442, 2000]}
VT = [_V[min(i, j), max(i, j)] for i in range(5) for j in range(5)]
_C = [[6768, 5514, 3780, 1332, 0, -852, -504, -408, 0], [-768, -210, -1032, -114, -36, 1188, 606, 924, 0], [6768, 2730, 1974, -1230, 1824, 1614, 3132, -1116, 0]]
_R = [[0, 294, 222, 426, -48, -180, -660, -552, -768], [0, -372, 678, -66, 0, -1320, -678, -888, 0], [0, 2190, 852, 2604, -1032, 216, -1500, 1800, 768]]
CT = [_C[0], _C[1], _C[1], _C[2]]; RT = [_R[0], _R[1], _R[1], _R[2]]
def cells(M, v, n):    # cells met by v.  Box passes: open cells.  Centre pass with ridge modes: closed cells, because the smooth part of mode H is only continuous inside the cell of the box
    l, h = v
    if not M.grad and not M.nv and M.fl: a = min(n-1, max(0, -((-l) >> B)-1)); return a, max(a, min(n-1, h >> B))
    a = 0 if l < 0 else min(n-1, l >> B); b = n-1 if h >= n << B else -((-h) >> B)-1; return a, max(a, b)
def loc(v, j, n): return tk(cap(v, j << B, LIM if j == n-1 else (j+1) << B), -j)
# ---- ridges: b1=min(U,S)-US, b2=min(U,1-S)-U(1-S) ; 2b1=e1.(1,u,v,uv)+q1, 2b2=e2.(1,u,v,uv)+q2
def rmode(M, i, p, finite, single):        # 0,1: one branch | 2: linear mean + noise (one cell pair only) | 3: hull of slopes | 4: everything noise | 5: plain interval
    if M.fl >> i & 1:
        if finite and not M.fz >> i & 1:
            if not single and M.grad: raise Bad
            return 2
        return 4
    if p[1] <= 0: return 0
    if p[0] >= 0: return 1
    return 5 if M.nv else 3
def setlin(mu, mv, c, cU, cS, cUS):        # c+cU U+cS S+cUS US in (1,u,v,uv) ; U=1-u if mu, S=1-v if mv
    a, b = (1, -1) if mu else (0, 1); g, d = (1, -1) if mv else (0, 1); return c+cU*a+cS*g+cUS*a*g, cU*b+cUS*b*g, cS*d+cUS*a*d, cUS*b*d
E0 = (0, 0, 0, 0)
def cellB(M, u, v, i, j, ident, single):   # -> (i, j, norm, u, v, uv, e1, q1, e2, q2)
    mu, mv = i > 1, j > 1; U = krs(1, u) if mu else u; S = krs(1, v) if mv else v; p = tsub(U, S); q = tsub(krs(1, U), S); q1 = q2 = None
    def rng(x, y): U_, S_ = U[0], S[0]; return kI(2, (min(x[0], y[0]), min(x[1], y[1])))
    m = rmode(M, ident, p[0], True, single); e1 = setlin(mu, mv, 0, 2, 0, -2) if m == 0 else setlin(mu, mv, 0, 0, 2, -2) if m in (1, 3) else setlin(mu, mv, 0, 1, 1, -2) if m == 2 else E0
    if m == 3: q1 = ti(2, min0(p))
    elif m == 2: q1 = noise((-mag(p[0]), 0))
    elif m >= 4: z = rng(mul(U[0], sub(U1, S[0])), mul(S[0], sub(U1, U[0]))); q1 = noise(z) if m == 4 else cst(z)
    m = rmode(M, ident+1, q[0], True, single); e2 = setlin(mu, mv, 2, -2, -2, 2) if m == 0 else setlin(mu, mv, 0, 0, 0, 2) if m in (1, 3) else setlin(mu, mv, 1, -1, -1, 2) if m == 2 else E0
    if m == 3: q2 = ti(2, min0(q))
    elif m == 2: q2 = noise((-mag(q[0]), 0))
    elif m >= 4: z = rng(mul(U[0], S[0]), mul(sub(U1, S[0]), sub(U1, U[0]))); q2 = noise(z) if m == 4 else cst(z)
    return i, j, False, u, v, tmul(u, v), e1, q1, e2, q2
def cellN(M, u, v, i, rm, ident):          # the same divided by v (cell j=0, S=v): coordinates (.,.,1,u) ; rm=(4-b)/v for i=3 ; for i=0 U/v>=1 is known
    mu = i > 1; U = krs(1, u) if mu else u; q1 = q2 = None
    def lin(k, kU): return 0, 0, k+(kU if mu else 0), -kU if mu else kU
    def ratio(r, ident, eA, eB, top):      # contribution 2 min(r - ., top) with r a ratio, top the other branch
        t, inf, _ = r; p = (t[0][0]-ONE, LIM if inf else t[0][1]-ONE); m = rmode(M, ident, p, False, False)
        if m == 3 and inf: raise Bad
        if m == 0: return eA, ti(2, t)
        if m == 1: return eB, None
        if m == 3: return eB, ti(2, min0(tk(t, -1)))
        v1 = sub(U1, v[0]); z = (min(max(0, t[0][0])*max(0, v1[0]) >> B, top[0]), top[1] if inf else min(mc(max(0, t[0][1]), max(0, v1[1])), top[1])); z = kI(2, z)
        return E0, noise(z) if m == 4 else cst(z)
    if i == 0: e1 = lin(2, -2)
    else: e1, q1 = ratio(rm if i == 3 and rm is not None else rdiv(U, v), ident, lin(0, -2), lin(2, -2), sub(U1, U[0]))
    e2, q2 = ratio(rdiv(krs(1, U), v), ident+1, lin(-2, 2), lin(0, 2), U[0])
    return i, 0, True, u, None, None, e1, q1, e2, q2
def node(c, n):                            # integer coefficients of k8 at angle node n in the coordinates (1,u,v,uv,q1,q2)
    i, j, e1, e2 = c[0], c[1], c[6], c[8]; k = 2*(3-i if i > 1 else i)+(3-j if j > 1 else j); x = (i > 1) != (j > 1); cc, cr = (-CT[k][8-n], -RT[k][8-n]) if x else (CT[k][n], RT[k][n])
    a, b, d, e = VT[i*5+j][n], VT[i*5+j+1][n], VT[i*5+5+j][n], VT[i*5+6+j][n]; V = (8*a, 8*(d-a), 8*(b-a), 8*(e-d-b+a)); return tuple(V[k]+cc*e1[k]+cr*e2[k] for k in range(4))+(cc, cr)
def csub(p, q): return tuple(a-b for a, b in zip(p, q))
def caxpy(p, m, q): return tuple(a+m*b for a, b in zip(p, q))
def dot(k, c):
    if c[2]: return tk(ti(k[3], c[3]), k[2]) if k[3] else C(k[2])
    return tk(tadd(tadd(ti(k[1], c[3]), ti(k[2], c[4])), ti(k[3], c[5])), k[0])
def rterm(c0, c1, z, q):                   # (c0+c1 z) q
    if q[1] is not None: return noise(mul(add(I(c0), kI(c1, z[0])), q[1]))
    return tmul(tk(ti(c1, z), c0), q)
def avgC(M, c, A, e0, d, nmax):               # [k8(node e0)-k8(e0+d A)]/A
    a, b = cells(M, A[0], nmax); out = None; K0 = node(c, e0); q1, q2 = c[7], c[9]
    for n in range(a, b+1):
        P = csub(K0, node(c, e0+d*n)); D = csub(csub(K0, node(c, e0+d*(n+1))), P); r = dot(D, c)
        if n > 0:
            m = caxpy(P, -n, D); iA = tdiv(C(1), cap(A, n << B, LIM if n == nmax-1 else (n+1) << B)); r = tadd(r, tmul(dot(m, c), iA))
            if q1: r = tadd(r, rterm(D[4], m[4], iA, q1))
            if q2: r = tadd(r, rterm(D[5], m[5], iA, q2))
        else:
            if q1: r = tadd(r, ti(D[4], q1))
            if q2: r = tadd(r, ti(D[5], q2))
        out = r if out is None else thull(out, r)
    return out
def Xav0(M, b, c, A, end, norm, ident, rm):   # average of the k8-slope over [0,A] (from angle 0 or from angle 8), divided by the side c if norm
    ia, ib = cells(M, b[0], 4); ja, jb = cells(M, c[0], 4); sg = ia == ib and ja == jb; out = None; e0, d = (8, -1) if end else (0, 1)
    for i in range(ia, ib+1):
        for j in range(ja, jb+1):
            u, v = loc(b, i, 4), loc(c, j, 4)
            if norm and j == 0: r = avgC(M, cellN(M, u, v, i, rm, ident), A, e0, d, 8)
            else:
                r = avgC(M, cellB(M, u, v, i, j, ident, sg and not norm), A, e0, d, 8)
                if norm: r = tdiv(r, c)
            out = r if out is None else thull(out, r)
    return out
def Xav(M, b, c, A, end, norm, ident, rm=None): return site(M, one(b[0], 4) and one(c[0], 4) and one(A[0], 8), [b, c, A], rm, lambda M, x, r: Xav0(M, *x, end, norm, ident, r))
def interp(M, c, D):                          # linear interpolation of k8 in the angle
    a, b = cells(M, D[0], 8); out = None; q1, q2 = c[7], c[9]
    for k in range(a, b+1):
        w = loc(D, k, 8); P = node(c, k); Q = csub(node(c, k+1), P); r = tadd(dot(P, c), tmul(w, dot(Q, c)))
        if q1: r = tadd(r, rterm(P[4], Q[4], w, q1))
        if q2: r = tadd(r, rterm(P[5], Q[5], w, q2))
        out = r if out is None else thull(out, r)
    return out
def Dq0(M, a, c, D, rq, ident):             # [k8(c,a,D)-k8(c,0)]/a , 0<=a<=1
    ja, jb = cells(M, c[0], 4); out = None
    for j in range(ja, jb+1): r = interp(M, cellN(M, loc(c, j, 4), a, j, rq, ident), D); out = r if out is None else thull(out, r)
    return out
def Dq(M, a, c, D, rq, ident): return site(M, one(c[0], 4) and one(D[0], 8), [a, c, D], rq, lambda M, x, r: Dq0(M, *x, r, ident))
def K80(M, a, b, D, ident):
    ia, ib = cells(M, a[0], 4); ja, jb = cells(M, b[0], 4); sg = ia == ib and ja == jb; out = None
    for i in range(ia, ib+1):
        for j in range(ja, jb+1): r = interp(M, cellB(M, loc(a, i, 4), loc(b, j, 4), i, j, ident, sg), D); out = r if out is None else thull(out, r)
    return out
def K8(M, a, b, D, ident): return site(M, one(a[0], 4) and one(b[0], 4) and one(D[0], 8), [a, b, D], None, lambda M, x, r: K80(M, *x, ident))
# ---- mean slope of tau between l and h, in units 0.128.  At l=h on a node of tau the quotient has no value of its own, so a constant slope is never decided at a point:
# site modes (fl,fz): (0,1) constant +1, (1,1) constant -1 (both verified on the box, then used as they are at the centre) ; (1,0) noise ; (0,0) difference quotient, needs h>l
TG = (-1, 1, 1, -1, 1, -1, -1, 1); TA = (0, -2, -2, 4, -4, 6, 6, -8)
def tauP(M, x):
    a, b = cells(M, x[0], 8); out = None
    for k in range(a, b+1): y = cap(x, -LIM if k == 0 else k << B, LIM if k == 7 else (k+1) << B); r = tk(y if TG[k] > 0 else tneg(y), TA[k]); out = r if out is None else thull(out, r)
    return out
def tsl(M, l, h, ident):
    a, b = cells(M, (max(0, min(l[0][0], h[0][0])), max(0, max(l[0][1], h[0][1]))), 8); S = TG[a:b+1]; lo, hi = min(S), max(S); m = (lo << B, hi << B)
    if M.nv:
        if lo == hi: return cst(m)
    else:
        f, z = M.fl >> ident & 1, M.fz >> ident & 1; k = -1 if f else 1
        if z:
            if M.grad and not lo == hi == k: raise Bad
            return C(k)
        if f: return noise(m)
    if M.nv and h[0][0]-l[0][1] <= 0: return cst(m)
    def quot(M, x, _):
        l, h = x; df = tsub(h, l)
        if df[0][0] <= 0: raise Bad
        q = tdiv(tsub(tauP(M, h), tauP(M, l)), df); s = cp(q[0], *m); s = s if s[0] <= s[1] else m; return s, q[1], q[2], s
    return site(M, False, [l, h], None, quot)
# ================================================================ charts (scale: 6000 F/h / normaliser)
def need(c):                               # side conditions
    if not c: raise Bad
def lagr(M, F, g, sel=0): return tsub(F, ti(M.k, g)) if M.k and M.sel == sel else F        # F-k g
def flatP(M, a, t, b, w, mq, clamp):       # type +, obtuse vertex between a=t b<=b, angle 8-w ; normaliser a w
    sa, sb, ca, cb, cw, sw = fn(SNC, a), fn(SNC, b), fn(COS, a), fn(COS, b), fn(COS, w), fn(SNC, w); ts = tmul(t, sa); tc = tmul(ts, cb); wsw = tmul(w, sw)
    d1 = tadd(tmul(ca, sb), tmul(tc, cw)); p1 = tmul(ts, wsw); d2 = tadd(tc, tmul(tmul(sb, ca), cw)); need(d1[0][0] > 0 and d2[0][0] > 0); sc = tsqrt(tadd(tsq(p1), tsq(d1)))
    t1 = tk(t, 1); q = tdiv(tmul(tmul(sa, sb), tmul(w, fn(VRC, w))), tadd(tmul(t1, fn(SNC, tmul(b, t1))), sc)); aw = tmul(a, w); E = ti(2, tmul(q, fe(ATQ, tmul(aw, q))))
    rcm = krs(1, tmul(E, w)); c = tadd(b, tmul(a, rcm)); mm = radd(mq, tneg(rcm))
    if M.chk:
        if c[0][0] > 4*ONE or (not mm[1] and mm[0][0][1] < 0) or (a[0][1] <= A0 and w[0][0] >= W1): raise Skip
        raise Bad
    g0 = mm; need(not (M.k and g0[1]))
    if clamp:
        if not mm[1]: mm = fin(max0(mm[0]))
        c = krs(4, max0(krs(4, c)))
    y1 = tdiv(p1, d1); q1 = fe(ATQ, y1); A = tmul(y1, q1); Aq = tdiv(tmul(q1, tmul(sa, sw)), d1); y2 = tdiv(tmul(sb, wsw), d2); q2 = fe(ATQ, y2); Bw = tdiv(tmul(q2, tmul(sb, sw)), d2)
    r = tadd(tadd(tmul(Xav(M, c, b, A, 0, True, 0), Aq), tmul(Xav(M, c, a, tmul(Bw, w), 0, True, 2, mm), Bw)), Xav(M, b, a, w, 1, True, 4, mq))
    e = tmul(aw, E); m = tsub(tadd(tsl(M, tsub(a, e), a, 6), tsl(M, tsub(b, e), b, 7)), tsl(M, c, tadd(c, e), 8)); r = tadd(r, tmul(E, tk(ti(768, m), -6000)))
    nm = ONE-mq[0][0][0]                       # -2 (a+b-4)^+/(a w), and (a+b-4)/(a w)<=E if c<=4
    if nm > 0:
        if not M.nv: r = tsub(r, ti(12000, tdiv(max0(krs(1, mq[0])), w) if not mq[1] and w[0][0] > 0 else E))
        else:
            top = max(0, E[0][1])
            if w[0][0] > 0: top = min(top, -((-nm << B)//w[0][0]))
            r = tadd(r, noise((-12000*top, 0)))
    return r if g0[1] else lagr(M, r, g0[0])
def R1(M, x): t, b, w = x; a = tmul(t, b); return flatP(M, a, t, b, w, rdiv(krs(4, b), a), False)
def R11(M, x): a, m, w = x; b = krs(4, tmul(m, a)); return flatP(M, a, tdiv(a, b), b, w, fin(m), True)
def R12(M, x): v, q, w = x; a = tmul(v, q); b = krs(4, q); return flatP(M, a, tdiv(a, b), b, w, rdiv(C(1), v), True)
def R2(M, x):                              # type -, vertex between a and c=4-m a with angle 8-w ; normaliser a w
    a, m, w = x; ma = tmul(m, a); c = krs(4, ma); sa, sna, ca, sc, cc, cw, sw = fn(SNC, a), fn(SIN, a), fn(COS, a), fn(COS, ma), fn(SIN, ma), fn(COS, w), fn(SNC, w); sinw = tmul(w, sw)
    if M.chk and (c[0][1] < a[0][0] or (a[0][1] <= A0 and w[0][0] >= W1)): raise Skip
    d1 = tadd(tmul(ca, sc), tmul(tmul(sna, cc), cw)); p1 = tmul(sna, sinw); d2 = tadd(tmul(cc, sna), tmul(tmul(sc, ca), cw)); need(d1[0][0] > 0 and d2[0][0] > 0); sb = tsqrt(tadd(tsq(p1), tsq(d1)))
    q = tdiv(tmul(tmul(sa, sc), tmul(w, fn(VRC, w))), tadd(fn(COS, tmul(a, krs(1, m))), sb)); aw = tmul(a, w); E = ti(2, tmul(q, fe(ATQ, tmul(aw, q)))); mb = tsub(krs(1, m), tmul(E, w)); b = krs(4, tmul(a, mb))
    if M.chk:
        if mb[0][1] < 0 or b[0][1] < a[0][0]: raise Skip
        raise Bad
    y1 = tdiv(p1, d1); q1 = fe(ATQ, y1); A = tmul(y1, q1); Aq = tdiv(tmul(q1, tmul(sa, sw)), d1); y2 = tdiv(tmul(sc, sinw), d2); q2 = fe(ATQ, y2); Cw = tdiv(tmul(q2, tmul(sc, sw)), d2)
    r = tadd(tadd(tmul(Xav(M, b, c, A, 1, False, 0), Aq), Xav(M, c, a, w, 1, True, 2, fin(m))), tmul(Xav(M, b, a, tmul(Cw, w), 1, True, 4, fin(mb)), Cw)); e = tmul(aw, E)
    return lagr(M, tadd(r, tmul(E, tk(ti(768, tadd(tadd(tsl(M, tsub(a, e), a, 6), tsl(M, tsub(b, e), b, 7)), tsl(M, tsub(c, e), c, 8))), -18000))), mb)
def smallP(M, a, t, c, D, rq, qc):         # type +, small a=t c, angle D between a and c<=b ; normaliser a ; s1=(b-c)/a
    sa, sc, ca, cc, cB, sB = fn(SNC, a), fn(SNC, c), fn(COS, a), fn(COS, c), fn(COS, D), fn(SIN, D); sab = tmul(sa, cB); tc = tmul(t, cc)
    Px = tmul(sc, sB); Cx = tsub(tmul(tc, sa), tmul(tmul(sc, ca), cB)); sb = tsqrt(tadd(tsq(Px), tsq(Cx))); y = tdiv(tsub(tmul(tc, fn(VRC, a)), tmul(sab, sc)), tadd(sb, sc)); s1 = ti(2, tmul(y, fe(ATQ, tmul(a, y))))
    b = tadd(c, tmul(a, s1)); rr = radd(rq, tneg(s1))
    if M.chk:
        if s1[0][1] < 0 or b[0][0] > 4*ONE or (not rr[1] and rr[0][0][1] < 0) or (s1[0][1] <= S0 and qc[0][1] <= Q0 and a[0][1] <= AC) or (a[0][0] >= A7 and qc[0][1] <= R0): raise Skip
        raise Bad
    d = tsub(tmul(ca, sc), tmul(tc, sab)); need(d[0][0] > 0)
    g0 = rr; need(not (M.k and g0[1]))
    if not rr[1]: rr = fin(max0(rr[0]))
    b = krs(4, max0(krs(4, b))); sd = tdiv(tmul(sa, sB), d); y1 = tmul(t, sd); q1 = fe(ATQ, y1); Ac = tmul(q1, sd); A = tmul(y1, q1); Cn = ang2T(Px, Cx)
    F = tsub(tsub(tadd(tk(ti(6768, s1), -6000), tmul(Xav(M, b, c, A, 0, True, 0), Ac)), Dq(M, a, c, D, rq, 2)), Dq(M, a, b, Cn, rr, 4))
    return F if g0[1] else lagr(M, F, g0[0])
def outA0(M, a):
    if M.chk and a[0][0] > A0: raise Skip
def R3(M, x): t, c, D = x; a = tmul(t, c); q = krs(4, c); outA0(M, a); return smallP(M, a, t, c, D, rdiv(q, a), q)
def R13(M, x): a, m, D = x; q = tmul(m, a); c = krs(4, q); return smallP(M, a, tdiv(a, c), c, D, fin(m), q)
def R14(M, x): v, q, D = x; a = tmul(v, q); c = krs(4, q); outA0(M, a); return smallP(M, a, tdiv(a, c), c, D, rdiv(C(1), v), q)
def R4(M, x):                              # type -, small a, c=4-m a, angle D ; normaliser a
    a, m, D = x; ma = tmul(m, a); c = krs(4, ma); sa = fn(SNC, a); sna = tmul(a, sa); ca, sc, cc, cB, sB = fn(COS, a), fn(COS, ma), fn(SIN, ma), fn(COS, D), fn(SIN, D); scc = tmul(sc, ca)
    Px = tmul(sc, sB); Cx = tsub(tmul(cc, sna), tmul(scc, cB)); sb = tsqrt(tadd(tsq(Px), tsq(Cx))); y = tdiv(tsub(tmul(cc, tmul(a, fn(VRC, a))), tmul(tmul(sa, sc), cB)), tadd(sb, sc)); dl = ti(2, tmul(y, fe(ATQ, tmul(a, y)))); rr = tsub(dl, m); ar = tmul(a, rr); b = krs(4, ar)
    if M.chk:
        if rr[0][1] < 0 or (dl[0][1] <= S0 and a[0][1] <= AC) or (a[0][0] >= A7 and ma[0][1] <= R0 and ar[0][1] <= R0): raise Skip
        raise Bad
    d = tsub(scc, tmul(tmul(sna, cc), cB)); need(d[0][0] > 0); sd = tdiv(tmul(sa, sB), d); y1 = tmul(a, sd); q1 = fe(ATQ, y1); Aa = tmul(q1, sd); A = tmul(y1, q1); Cn = krs(8, ang2T(Px, Cx))
    return lagr(M, tsub(tsub(tadd(tk(ti(6768, dl), -6000), tmul(Xav(M, b, c, A, 1, False, 0), Aa)), Dq(M, a, c, D, fin(m), 2)), Dq(M, a, b, Cn, fin(rr), 4)), rr)
def avgD0(M, b, c, s, r0, ident):           # [k8(b,c,4+r s)-k8(b,c,4)]/r
    ia, ib = cells(M, b[0], 4); ja, jb = cells(M, c[0], 4); sg = ia == ib and ja == jb; dv = tmul(r0, s); out = None
    for i in range(ia, ib+1):
        for j in range(ja, jb+1):
            cb = cellB(M, loc(b, i, 4), loc(c, j, 4), i, j, ident, sg)
            if s[0][1] >= 0: q = tneg(tmul(cap(s, 0, LIM), avgC(M, cb, cap(dv, 0, LIM), 4, 1, 4))); out = q if out is None else thull(out, q)
            if s[0][0] < 0: q = tmul(cap(s, -LIM, 0), avgC(M, cb, tneg(cap(dv, -LIM, 0)), 4, -1, 4)); out = q if out is None else thull(out, q)
    return out
def avgD(M, b, c, s, r0, ident): return site(M, one(b[0], 4) and one(c[0], 4) and (s[0][0] >= 0 or s[0][1] < 0) and mag(mul(r0[0], s[0])) <= ONE, [b, c, s, r0], None, lambda M, x, r: avgD0(M, *x, ident))
def node900(M, r, a, rh, ident):            # [k8(4-r rh,a,4)-k8(4,a,4)]/r ; rh None: 1
    U = tmul(r, rh) if rh else r; u = krs(1, U); ja, jb = cells(M, a[0], 4); out = None
    def mnr(p, k, ident):
        q, inf, _ = rdiv(tmul(k, u), r); m = rmode(M, ident, (p[0][0]-(LIM if inf else q[0][1]), p[0][1]-q[0][0]), False, False)
        if m == 3 and inf: raise Bad
        if m == 0: return p
        if m == 1: return q
        if m == 3: return tadd(p, min0(tsub(q, p)))
        z = (min(p[0][0], q[0][0]), p[0][1] if inf else min(p[0][1], q[0][1])); return noise(z) if m == 4 else cst(z)
    for j in range(ja, jb+1):
        v = loc(a, j, 4); mv = j > 1; S = krs(1, v) if mv else v; hS = tmul(rh, S) if rh else S; h1 = tsub(rh, hS) if rh else krs(1, S); b1 = mnr(h1, S, ident); b2 = mnr(hS, krs(1, S), ident+1)
        k = 3-j if mv else j; g = 2 if mv else -2; d0 = 8*(VT[15+j][4]-VT[20+j][4]); d1 = 8*(VT[16+j][4]-VT[21+j][4])-d0; V = tk(ti(d1, v), d0)
        if rh: V = tmul(rh, V)
        q = tadd(tadd(V, ti(g*CT[k][4], b1)), ti(g*RT[k][4], b2)); out = q if out is None else thull(out, q)
    return out
def node90(M, r, rh, a, ident): return site(M, one(a[0], 4), [r, a]+([rh] if rh else []), None, lambda M, x, _: node900(M, x[0], x[1], x[2] if rh else None, ident))
def R7(M, x):                              # apex: both sides near 4, b=4-r, c=4-z r, angle A ; normaliser r
    r, z, A = x; Q = tmul(z, r); low = A[0][1] <= 4*ONE if M.nv else not M.fz >> 9 & 1; need(not (M.nv or M.grad) or (A[0][1] <= 4*ONE if low else A[0][0] >= 4*ONE)); cr, cq, cA, sA, scr, scq = fn(COS, r), fn(COS, Q), fn(COS, A), fn(SIN, A), fn(SNC, r), tmul(z, fn(SNC, Q))
    n0 = tsub(tmul(scq, cr), tmul(tmul(scr, cq), cA)); n1 = tsub(tmul(scr, cq), tmul(tmul(scq, cr), cA)); qs = tmul(cq, sA); rs = tmul(cr, sA); sav = tsqrt(tadd(tsq(qs), tsq(tmul(r, n0))))
    N = tsub(tmul(cA, tadd(fn(VRC, r), tmul(cr, tmul(tsq(z), fn(VRC, Q))))), tmul(scr, scq)); y = tdiv(tmul(r, N), tadd(sav, sA)); dq = ti(2, tmul(y, fe(ATQ, tmul(r, y)))); tA = A if low else krs(8, A); dth = tneg(dq) if low else dq; a = tsub(tA, tmul(r, dth))
    if M.chk:
        if a[0][0] >= 4*ONE-XF or a[0][1] <= A7: raise Skip
        raise Bad
    F = tadd(ti(6000, tadd(tk(z, 1), dth)), ti(1536, tmul(dth, tsl(M, tA, a, 8))))
    def base(M, x, _):                         # [k8(4-r,4-z r,A)-k8(4,4,A)]/r
        A, z, r = x; ka, kb = cells(M, A[0], 8); out = None; zr = tmul(z, r); z1 = tk(z, 1)
        def li(n): p, q, s, cc, rr = VT[24][n], VT[19][n], VT[18][n], CT[0][n], RT[0][n]; return tadd(tadd(ti(8*(q-p), z1), ti(2*cc, z)), ti(8*(s-2*q+p)-2*cc+2*rr, zr))
        for k in range(ka, kb+1): p = li(k); e = tadd(p, tmul(loc(A, k, 8), tsub(li(k+1), p))); out = e if out is None else thull(out, e)
        return out
    F = tsub(F, site(M, one(A[0], 8), [A, z, r], None, base))
    for side in (0, 1):
        q = tdiv(n1, rs) if side else tdiv(n0, qs); bq = tmul(q, fe(ATQ, tmul(r, q))); F = tsub(tsub(F, avgD(M, krs(4, Q if side else r), a, tneg(bq) if low else bq, r, side*2)), node90(M, r, z if side else None, a, 4+2*side))
    return F
def frame(md):                             # X>=Y=X s>=Z ; md 0: type +, Z=Y t, all angles <=4 ; 1: type +, Z=tau X Y, last angle >=4 ; 2: type -, Z=Y t ; normaliser 4 X Y
    pos = md != 2; sgn = (lambda v: v) if pos else tneg; kl = 351 if pos else 48; kz = 351 if md == 0 else 48; ml = 666 if pos else -426; mz = 666 if md == 0 else -426
    def f(M, x):
        X, s, t = x; tau = t
        if md == 1: t = tmul(tau, X)
        Y = tmul(X, s); Z = tmul(Y, t); st = tmul(s, t); XY = tmul(X, Y); P, Q, W, cP, cQ, cR = fn(SNC, X), fn(SNC, Y), fn(SNC, Z), fn(COS, X), fn(COS, Y), fn(COS, Z); PQ = tmul(P, Q)
        if M.chk:
            if md == 0 and tsub(tmul(t, W), tmul(X, PQ))[0][1] < 0 or md == 1 and tsub(tmul(tau, W), PQ)[0][0] > 0: raise Skip
            raise Bad
        cqr, cpr, cpq = tmul(cQ, cR), tmul(cP, cR), tmul(cP, cQ); WY = tmul(W, tmul(st, Y)); WX = tmul(W, tmul(t, X)); ux = tdiv(tsub(P, sgn(tmul(Q, WY))), cqr); uy = tdiv(tsub(Q, sgn(tmul(P, WX))), cpr); uy2 = tdiv(tsub(tmul(t, W), sgn(tmul(X, PQ))), cpq); ux2 = tmul(s, uy2)
        dx, dy, dz = tmul(X, ux), tmul(Y, uy), tmul(Y, uy2); need(max(mag(dx[0]), mag(dy[0]), mag(dz[0])) < 3*ONE >> 3)      # sin(pi/8) > 3/8: the angles stay in the cells next to 4
        Dx, Dy, nz = tmul(ux, fe(ASQ, dx)), tmul(uy, fe(ASQ, dy)), fe(ASQ, dz); DY, DX = tmul(uy2, nz), tmul(ux2, nz); vP, vQ, vR = fn(VRC, X), fn(VRC, Y), fn(VRC, Z)
        def two(num, den): q = tdiv(num, den); return ti(2, tmul(q, fe(ATQ, tmul(XY, q))))
        def rt(d): return tsqrt(krs(1, tsq(d)))
        ex = two(tdiv(tsub(sgn(tmul(tmul(Q, W), st)), tmul(tmul(P, Y), tadd(vQ, tmul(cQ, tmul(tsq(t), vR))))), cqr), tadd(cP, rt(dx))); ey = two(tdiv(tsub(sgn(tmul(tmul(P, W), t)), tmul(tmul(Q, X), tadd(vP, tmul(cP, tmul(tsq(st), vR))))), cpr), tadd(cQ, rt(dy)))
        if md == 1: DY, DX = tneg(DY), tneg(DX); ez = tsub(tau, tmul(tdiv(tsub(PQ, tmul(W, tau)), cpq), nz))
        else: ez = two(tdiv(tsub(sgn(PQ), tmul(WX, tadd(vP, tmul(cP, tmul(tsq(s), vQ))))), cpq), tadd(cR, rt(dz)))
        r = tadd(ti(1116, tadd(tadd(ex, ey), ez)), ti(280, tadd(tadd(tadd(tmul(Dx, tk(t, 1)), tmul(Dy, tk(st, 1))), DY), DX)))
        r = tsub(tsub(tsub(r, tmul(st, tk(ti(kl, tmul(Dx, X)), 92))), tmul(t, tk(ti(kl, tmul(Dy, Y)), 92))), tk(ti(kz, tmul(DY, Y)), 92)); return tsub(tsub(r, ti(ml, tadd(tmul(t, Dx), tmul(st, Dy)))), ti(mz, DX))
    return f
def angs(xs, sg):                          # the three angles: tan^2(A_i/2)=f_p f_q/(f_3 f_i)
    S = hf(add(add(xs[0], xs[1]), xs[2])); cl = lambda v: (max(v[0], 0), max(v[1], 0)); r = [sqT(cl(tab(SIN if sg > 0 else COS, cl(hf(sub(add(xs[(i+1) % 3], xs[(i+2) % 3]), xs[i]))))[0]))[0] for i in range(3)]
    r.append(sqT(cl(tab(SIN, cl(S if sg > 0 else sub(S, I(4))))[0]))[0]); A = []
    for i in range(3): v = kI(2, ang2J(mul(r[(i+1) % 3], r[(i+2) % 3]), mul(r[3], r[i]))); A.append((v[0], min(v[1], 8*ONE)))
    return r, A
def EXT(sg):                               # sides a<=b<=c ; no normaliser
    def f(M, x):
        xs = [t[0] for t in x]
        if M.chk:
            a, b, c = xs
            if a[0] > b[1] or b[0] > c[1] or (c[0] > a[1]+b[1] if sg > 0 else a[1]+b[1]+c[1] < 8*ONE) or a[1] <= A0 or a[0] >= 4*ONE-XF or b[0] >= 4*ONE-R0: raise Skip
            s0, s1, c0, c1, c2, cw = tab(SIN, a)[0], tab(SIN, b)[0], tab(COS, a)[0], tab(COS, b)[0], tab(COS, c)[0], tab(COS, (W0, W0))[0]; g = sub(mul(c0, c1), mul(cw, mul(s0, s1)))
            if sg > 0:
                if sub(g, c2)[0] >= 0: raise Skip
            elif a[1] <= AL and (add(g, c2)[0] >= 0 or add(sub(mul(c0, c2), mul(cw, mul(s0, tab(SIN, c)[0]))), c1)[0] >= 0): raise Skip
            raise Bad
        r, A = angs(xs, sg); G = [N3]*3; Z = A
        if M.grad:                             # sin x_p sin x_q sin A_i does not depend on i, so dA_i/dx_i=1/(sin x_p sin A_q)=1/(sin x_q sin A_p) and dA_i/dx_p=-cos A_q/(sin x_p sin A_q) ; type -: opposite signs
            need(min(v[0] for v in r) > 0); si = [tab(SIN, v)[0] for v in xs]; ys = [t[3] for t in x] if M.ctr else [((v[0]+v[1]) >> 1,)*2 for v in xs]; Y = angs(ys, sg)[1]
            def slopes(A):
                sn = [tab(SIN, v)[0] for v in A]; need(min(v[0] for v in sn) > 0); cs = [tab(COS, v)[0] for v in A]; G = []
                for i in range(3):
                    p, q = (i+1) % 3, (i+2) % 3; u, w = div(U1, mul(si[p], sn[q])), div(U1, mul(si[q], sn[p])); a, b = mul(cs[q], u), mul(cs[p], w); u = max(u[0], w[0]), min(u[1], w[1]); need(u[0] <= u[1])
                    g = [None]*4; g[i], g[p], g[q] = (u, neg(a), neg(b)) if sg > 0 else (neg(u), a, b); G.append(g)
                return G
            G = slopes(A); V = []
            for i in range(3):                 # refinement: A(x) in A(y)+sum g_i (x_i-y_i)
                v = Y[i]
                for k in range(3): v = add(v, mul(G[i][k], sub(xs[k], ys[k])))
                v = max(v[0], A[i][0]), min(v[1], A[i][1]); need(v[0] <= v[1]); V.append(v)
            A = V; free = [t[2] != N3 for t in x]+[False]; G = [tuple(q if e else None for q, e in zip(g, free)) if any(free) else N3 for g in slopes(A)]; Z = Y if M.ctr and any(free) else A
        T = [(A[i], None, G[i], Z[i]) for i in range(3)]; F = tk(ti(-6000, tadd(tadd(x[0], x[1]), x[2])), 48000)
        for i in range(3): F = tsub(F, K8(M, x[(i+1) % 3], x[(i+2) % 3], T[i], 2*i))
        if sg < 0 and xs[0][1] > AL: need(not M.k); return F
        for i, v in ((0, T[2]), (1, T[1]))[:1 if sg > 0 else 2]: F = lagr(M, F, tsub(cst((8*ONE-W0,)*2), v), i)
        return F
    return f
# ---- cluster charts: one box each, two (one) linear coefficients must be positive
def clP():
    F = lambda t, x: tab(t, x)[0]; P = lambda n: (n, n); a, W, s, H, ha = P(AC), P(Q0), P(S0), TB.H, P(AC//2); sq = lambda v: sqT(v)[0]
    ta = div(F(SIN, ha), F(COS, ha)); cq = F(COS, W); tq = div(F(SIN, W), cq); k = div(H, F(SNC, ha)); th = div(ta, mul(H, ha)); sig = div(H, F(SNC, a)); xs = add(div(mul(s, sig), cq), mul(ta, tq)); nx = F(ASQ, xs); cn = sq(sub(U1, sqJ(xs)))
    ns = div(mul(nx, sig), cq); nu = div(mul(nx, mul(H, ta)), cq); kap = mul(s, k); lam = sq(sub(U1, sqJ(kap))); z = div(F(SIN, ha), cq); rh = div(mul(mul(H, F(ASQ, z)), div(U1, k)), cq); rl = sub(U1, div(mul(th, sqJ(kap)), add(U1, lam))); c3 = div(kI(213, ta), mul(cn, cq))
    need(add(a, W)[1] < ONE and add(mul(ns, s), mul(nu, W))[1] < ONE and mul(rh, a)[1] < ONE and W[1] < ONE//2)
    u1 = add(add(add(add(kI(558, div(mul(mul(th, s), sqJ(k)), add(U1, lam))), kI(140, mul(a, rh))), kI(280, ns)), kI(140, mul(nu, a))), kI(2, mul(c3, a))); u2 = add(add(kI(133, mul(W, rh)), kI(280, nu)), kI(3, c3))
    return min(846*ONE-u1[1], hf(kI(67, rl))[0]+92*ONE-u2[1])
def clM():
    F = lambda t, x: tab(t, x)[0]; P = lambda n: (n, n); a, s, H, ha = P(AC), P(S0), TB.H, P(AC//2); sq = lambda v: sqT(v)[0]
    cq = F(COS, P(mul(a, s)[1])); k = div(H, F(SNC, ha)); th = div(div(F(SIN, ha), F(COS, ha)), mul(H, ha)); kap = mul(s, k); lam = sq(sub(U1, sqJ(kap))); sig = div(H, F(SNC, a)); x = div(mul(s, sig), cq); n = div(mul(F(ASQ, x), sig), cq); z = div(F(SIN, ha), cq); rh = div(div(mul(H, F(ASQ, z)), k), cq)
    need(mul(n, s)[1] < ONE and mul(rh, a)[1] < ONE and add(a, mul(a, s))[1] < ONE); u = add(add(add(kI(558, div(mul(mul(th, s), sqJ(k)), add(U1, lam))), kI(140, mul(a, rh))), kI(76, mul(mul(sqJ(a), s), rh))), kI(280, n)); return 846*ONE-u[1]
# ================================================================ boxes and trees
o = ONE
CHART = {1: (R1, ((0, o), (0, 4*o-Q0), (0, W0)), 6), 2: (R2, ((0, AL), (0, o), (0, W0)), 5), 3: (R3, ((0, o), (0, 4*o-Q0), (BLO, 8*o-W1)), 2), 4: (R4, ((0, A0), (0, o), (4*o, 8*o-W1)), 0), 5: (clP, ((0, AC), (0, Q0), (0, S0)), 0), 6: (clM, ((0, AC), (0, o), (0, S0)), 0),
         7: (R7, ((0, R0), (0, o), (ALO, 8*o-ALO)), 4), 8: (frame(0), ((0, XF), (0, o), (0, o)), 0), 9: (frame(1), ((0, XF), (0, o), (0, TAU)), 0), 10: (frame(2), ((0, XF), (0, o), (0, o)), 0), 11: (R11, ((0, AMX), (0, o), (0, W0)), 4), 12: (R12, ((0, o), (0, Q0), (0, W0)), 4),
         13: (R13, ((0, A0), (0, o), (BLO, 8*o-W1)), 4), 14: (R14, ((0, o), (0, Q0), (BLO, 8*o-W1)), 0), 15: (EXT(1), ((A0, 4*o-XF), (A0, 4*o-R0), (A0, 4*o)), 7), 16: (EXT(-1), ((A0, 4*o-XF), (A0, 4*o-R0), (5*o//2, 4*o)), 7)}
FILES = {**{r: f'reg{r:02d}.json' for r in range(1, 15)}, 15: 'ext_pos.json', 16: 'ext_neg.json'}
def cut(l, h, nd):
    if nd:
        k = ((l >> B)+1) << B
        if k < h: return k
    return l+((h-l) >> 1)
def variables(box, c=None):                # the box coordinates ; c: centre, None: no slopes
    return tuple(cst(v) if c is None or v[0] == v[1] else (v, None, tuple(U1 if i == k else None for k in range(4)), (c[i], c[i])) for i, v in enumerate(box))
def clip(r, box):                          # every legal point of the box that chart r is responsible for lies in the smaller box
    (a, A), (b, D), (c, E) = box
    if r in (3, 14):                       # x0 x1<=A0
        if b > 0: A = min(A, -((-A0 << B)//b))
        if a > 0: D = min(D, -((-A0 << B)//a))
    elif r in (1, 12):                     # a=x0 x1 ; a<=A0 -> w<=W1
        if mc(A, D) <= A0: E = min(E, W1)
    elif r in (2, 11):                     # a=x0
        if A <= A0: E = min(E, W1)
        elif c >= W1: a = max(a, A0)
    elif r >= 15:                          # x0<=x1<=x2, x2<=x0+x1 or x0+x1+x2>=8
        for _ in (0, 1):
            b = max(b, a); c = max(c, b); D = min(D, E); A = min(A, D)
            if r == 15: E = min(E, A+D); b = max(b, c-A); a = max(a, c-D)
            else: a = max(a, 8*ONE-D-E); b = max(b, 8*ONE-A-E); c = max(c, 8*ONE-A-D)
    return ((a, A), (b, D), (c, E)) if a <= A and b <= D and c <= E else box
def check_out(F, box):
    try: F(Mode(False, True, True), variables(box))
    except Skip: return True
    except Bad: return False
    return False
def bound_iv(F, box): return full(F(Mode(False, True, False), variables(box)))[0]
def bound_c(r, box, n):                    # S(x)+N(x)-k g(x) >= S(c)+min N+sum min g_i (x_i-c_i)
    cc, n = n % 125, n//125; Order.mo = n & 1; k = n >> 1 & 7; box = clip(r, box); f = cc % 5, cc//5 % 5, cc//25; c = [l+((h-l)*q >> 2) for (l, h), q in zip(box, f)]
    try: s, n, g, z = CHART[r][0](Mode(True, False, False, n >> 5 & 1023, n >> 15, True, 125 << k if k else 0, n >> 4 & 1), variables(box, c))
    finally: Order.mo = 0
    return z[0]+(n[0] if n else 0)-sum(max(mc(q[1], m-l) if q[1] > 0 else 0, mc(-q[0], h-m) if q[0] < 0 else 0) for (l, h), m, q in zip(box, c, g) if q)
def bound(r, box, code): return bound_iv(CHART[r][0], box) if code == 4 else bound_c(r, box, code-5)
def leaf_ok(r, box, code):
    if code == 3: return check_out(CHART[r][0], box)
    try: return bound(r, box, code) > 0
    except (Bad, Skip): return False
def walk(tree, box, nd, p=0):              # yields (position, box, code) ; the caller checks that the list is used up exactly
    st = [box]
    while st:
        b = st.pop(); x = tree[p]; p += 1
        if x < 3:
            l, h = b[x]; z = cut(l, h, nd >> x & 1)
            if not l < z < h: raise Bad
            q = list(b); q[x] = (z, h); st.append(tuple(q)); q[x] = (l, z); st.append(tuple(q))
        else: yield p, b, x
    if p != len(tree): raise Bad
def check_constants():                     # consequences used in the coverage proof
    F = lambda t, x: tab(t, (x, x))[0]; m = mul
    return {'ALO: sin^2(ALO/2) <= sin^2(A7/2)-sin^2(R0)': sqJ(F(SIN, ALO//2))[1]+sqJ(F(SIN, R0))[1] <= sqJ(F(SIN, A7//2))[0], 'AMX: tan(AMX) cos(W0) >= tan(Q0)': m(m(F(SIN, AMX), F(COS, Q0)), F(COS, W0))[0] >= m(F(COS, AMX), F(SIN, Q0))[1],
            'TAU sin(h XF)/XF >= h^2': m((TAU, TAU), F(SNC, XF))[0] >= sqJ(TB.H)[1], 'BLO <= 8/3': 3*BLO <= 8*ONE, 'sin(XF) > sin(R0)^2': F(SIN, XF)[0] > sqJ(F(SIN, R0))[1], 'sin(pi/8) > 3/8': F(SIN, ONE)[0] > 3*ONE >> 3,
            'R0<=Q0, A7<=AC<=A0<=1<=AL, W1<=W0, R0<=XF, A0<=4-XF, A0<=5/2, A7<=4-XF': R0 <= Q0 and A7 <= AC <= A0 <= ONE <= AL and W1 <= W0 and R0 <= XF and A0 <= 4*ONE-XF and 2*A0 <= 5*ONE}
def job(a):
    r, L = a; F = CHART[r][0]
    if r in (5, 6):
        try: return [] if all(x[2] == 4 for x in L) and F() > 0 else L
        except Bad: return L
    return [x for x in L if not leaf_ok(r, x[1], x[2])]
def load(r, d=None):
    J = json.load(open(os.path.join(d or os.path.join(ROOT, 'workspace', 's6_certs'), FILES[r]))); assert J['region'] == r and J['B'] == B; return J['tree']
def main(av):
    import multiprocessing as mp, time
    J = load_tables(); np = 28
    if '-j' in av: i = av.index('-j'); np = int(av[i+1]); del av[i:i+2]
    d = None
    if '-d' in av: i = av.index('-d'); d = av[i+1]; del av[i:i+2]
    R = [int(x) for x in av] or list(range(1, 17)); bad = 0; tot = [0, 0, 0]; c = check_constants(); print('chart constants:', 'all inequalities verified' if all(c.values()) else c); bad += not all(c.values()); t0 = time.monotonic_ns()
    with mp.Pool(np, load_tables) as P:
        todo = []; cnt = {}
        for r in R:
            L = list(walk(load(r, d), CHART[r][1], CHART[r][2])); cnt[r] = [sum(x[2] == 3 for x in L), sum(x[2] == 4 for x in L), sum(x[2] > 4 for x in L)]; todo += [(r, L[i:i+40]) for i in range(0, len(L), 40)]
        fail = {r: 0 for r in R}
        for (r, _), f in zip(todo, P.imap(job, todo, 4)): fail[r] += len(f)
    for r in R: n = cnt[r]; print(f'chart {r:2d}: leaves {sum(n):6d} (outside {n[0]}, interval {n[1]}, centred {n[2]})  UNCLEARED {fail[r]}'); bad += fail[r]; tot = [a+b for a, b in zip(tot, n)]
    print(f'TOTAL leaves {sum(tot)} (outside {tot[0]}, interval {tot[1]}, centred {tot[2]}) UNCLEARED {sum(fail.values())} wall ms {(time.monotonic_ns()-t0)//1000000}'); print('S6 INT MIRROR', 'PASS' if not bad else 'FAIL'); return 1 if bad else 0
if __name__ == '__main__': sys.exit(main(sys.argv[1:]))
