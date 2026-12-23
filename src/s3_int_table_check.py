"""s3_int_table_check.py : pure-integer PROOF of every table entry (standard library, int only; the script a Lean proof would follow).
Entry k: cell [l,r]=[k,k+1]2^-sh, centre c, |d|<=rho=2^-(sh+1).  Elementary Taylor inequality |f(c+d)-f(c)-f'(c)d-f''(c)d^2/2| <= M|d|^3/6 with M>=sup|f'''| on the cell gives
   e0 >= |c0-f| + |c1-f'| rho + |c2-f''/2| rho^2 + M rho^3/6 + (1+rho) ulp      e1 >= |c1-f'| + 2|c2-f''/2| rho + M rho^2/2 + 2 ulp        (the ulp terms are the two floors of the look-up)
f(c), f'(c), f''(c) are enclosed at scale 2^P by alternating / geometric series with integer remainders.  Bounds of f''' (all elementary):
   SIN, COS: h^3 ; SNC=h int_0^1 cos(hxs)ds : h^4/4 ; VRC=h^2 int_0^1 (1-s)cos(hxs)ds : h^5/20 ; ATQ=(1/h)int_0^1 ds/(1+x^2 s^2), |(1/(1+u^2))'''|<=6 : 3/(2h) ; ASQ: Taylor coefficients >=0, so f'''(r) ; SQT: (3/8) l^(-5/2)
Monotonicity used by tab(): f' <= 0 for COS, SNC, VRC, ATQ and f' >= 0 for ASQ, SQT, SIN on [0,4] follow from the same integrals; here the sign of f'' is checked from the table (c2 with its error) outside the brackets [ka,kb),
and the global lower bound of f' inside them.   exit 0 iff every entry is proved"""
import json, os, sys
from math import isqrt
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); P = 128; U = 1 << P
class Q:                                    # interval [l,h]/2^P
    __slots__ = ('l', 'h')
    def __init__(s, l, h=None): s.l, s.h = l, l if h is None else h
    def __add__(a, b): return Q(a.l+b.l, a.h+b.h)
    def __sub__(a, b): return Q(a.l-b.h, a.h-b.l)
    def __neg__(a): return Q(-a.h, -a.l)
    def __mul__(a, b): p = (a.l*b.l, a.l*b.h, a.h*b.l, a.h*b.h); return Q(min(p) >> P, -(-max(p) >> P))
    def k(a, n, m=1): v = (a.l*n, a.h*n) if n >= 0 else (a.h*n, a.l*n); return Q(v[0]//m, -(-v[1]//m))       # times n/m
    def inv(b): assert b.l > 0; return Q(U*U//b.h, -(-U*U//b.l))
    def __truediv__(a, b): return a*b.inv()
    def sqrt(a): return Q(isqrt(a.l*U), isqrt(a.h*U)+1)
    def mag(a): return max(-a.l, a.h)
ONE = Q(U)
def atan_small(z, n=40):                    # 0<=z<=1/5 : alternating series, remainder <= first omitted term
    t = z*z; r = Q(0); p = z
    for k in range(n): r = r+p.k(-1 if k & 1 else 1, 2*k+1); p = p*t
    m = p.mag(); return Q(r.l-m, r.h+m)
def atan(z):                                # three halvings atan z = 2 atan(z/(1+sqrt(1+z^2)))
    for _ in range(3): z = z/(ONE+(ONE+z*z).sqrt())
    return atan_small(z).k(8)
PI = atan_small(Q(U//5, U//5+1)).k(16)-atan_small(Q(U//239, U//239+1)).k(4)            # Machin
H = PI.k(1, 8)
def sincos(x):                              # 0<=x<4 : after n terms the terms decrease and alternate
    t = x*x; s, c, p = Q(0), Q(0), ONE; k = 0
    while k < 60: (c, s)[0]; c = c+(p if k % 4 == 0 else -p) if k % 2 == 0 else c; s = s if k % 2 == 0 else s+(p if k % 4 == 1 else -p); k += 1; p = (p*x).k(1, k)
    m = p.mag()+1; return Q(s.l-m, s.h+m), Q(c.l-m, c.h+m)
def jet(name, x):                           # (f, f', f'') at the dyadic point x (x an exact Q)
    if name in ('SIN', 'COS', 'SNC', 'VRC'):
        s, c = sincos(H*x)
        if name == 'SIN': return s, H*c, -(H*H*s)
        if name == 'COS': return c, -(H*s), -(H*H*c)
        if name == 'SNC': f = s/x; g = (H*c-f)/x; return f, g, -((H*H*s+g.k(2))/x)
        f = (ONE-c)/(x*x); g = (H*s-(x*f).k(2))/(x*x); return f, g, (H*H*c-f.k(2)-(x*g).k(4))/(x*x)
    if name == 'ATQ': f = atan(x)/(H*x); w = (ONE+x*x).inv(); g = (w/H-f)/x; return f, g, -(((x*w*w/H).k(2)+g.k(2))/x)
    if name == 'ASQ': c = (ONE-x*x).sqrt(); f = atan(x/c)/(H*x); w = c.inv(); g = (w/H-f)/x; return f, g, (x*w*w*w/H-g.k(2))/x
    f = x.sqrt(); return f, f.inv().k(1, 2), -((f*x).inv().k(1, 4))
def m3(name, l, r):
    if name in ('SIN', 'COS'): return H*H*H
    if name == 'SNC': return (H*H*H*H).k(1, 4)
    if name == 'VRC': return (H*H*H*H*H).k(1, 20)
    if name == 'ATQ': return H.inv().k(3, 2)
    if name == 'ASQ': f, g, k = jet('ASQ', r); w = (ONE-r*r).sqrt().inv(); return ((ONE+(r*r).k(2))*w*w*w*w*w/H-k.k(3))/r
    return (l*l*l.sqrt()).inv().k(3, 8)
RANGE = {'SIN': (0, 8), 'COS': (0, 8), 'SNC': (0, 8), 'VRC': (0, 4), 'ATQ': (0, 2), 'ASQ': (0, 1), 'SQT': (0, 4)}
def check_table(J, name):                   # -> list of failing entries
    B = J['B']; T = J['tables'][name]; sh, k0 = T['sh'], T['k0']; E = T['entries']; S = P-B; bad = []; rho = U >> (sh+1); turn = J['turn'].get(name)
    for i, (c0, c1, c2, e0, e1) in enumerate(E):
        k = k0+i; l, r, c = Q((k*U) >> sh), Q(((k+1)*U) >> sh), Q(((2*k+1)*U) >> (sh+1)); f, g, q = jet(name, c); M = m3(name, l, r).h; R = Q(rho)
        a0, a1, a2 = (Q(c0 << S)-f).mag(), (Q(c1 << S)-g).mag(), (Q(c2 << S)-q.k(1, 2)).mag(); up = lambda x, y: -(-x*y >> P); ulp = 1 << S
        n0 = a0+up(a1, rho)+up(up(a2, rho), rho)+up(up(up(M, rho), rho), rho)//6+1+ulp+(ulp >> (sh+1)); n1 = a1+2*up(a2, rho)+up(up(M, rho), rho)//2+1+2*ulp
        ok = n0 <= e0 << S and n1 <= e1 << S
        s = Q(q.l-up(M, rho), q.h+up(M, rho))   # range of f'' on the cell
        if name in ('SIN', 'COS'): pass         # monotonicity of sin and cos on [0,pi/2], [pi/2,pi] is a library fact; brackets are at x=4 exactly
        elif turn:
            if k < turn['ka']: ok &= s.h < 0 or (k == 0 and q.h < up(M, rho))      # k=0: f''<=0 near 0 from the integral representation
            elif k >= turn['kb']: ok &= s.l > 0
            else: ok &= (turn['min'] << S) <= g.l-up(max(-s.l, s.h), rho)      # f' >= min on the bracket cells
        elif name == 'VRC': ok &= s.h < 0
        elif name == 'ASQ': ok &= s.l > 0 or k == 0
        else: ok &= s.h < 0
        if not ok: bad.append((name, k))
    lo, hi = RANGE[name]; need_last = (hi << sh) if name != 'ASQ' else 1 << (sh-1); need_first = 0 if name != 'SQT' else 1 << (sh-2)
    if not (k0 == need_first and k0+len(E)-1 >= need_last): bad.append((name, 'range'))
    return bad
def check_misc(J):
    B = J['B']; S = P-B; bad = []
    if not ((J['H'][0] << S) <= H.l and H.h <= J['H'][1] << S): bad.append('H')
    ih = H.inv()
    if not ((J['IH'][0] << S) <= ih.l and ih.h <= J['IH'][1] << S): bad.append('IH')
    if J['turn']['COS']['ka'] != J['turn']['COS']['kb'] or not (J['turn']['COS']['min'] << S) <= -H.h: bad.append('COS min')
    if not {'COS', 'SNC', 'ATQ'} == set(J['turn']): bad.append('turn')
    return bad
def work(a): J, n = a; return n, len(J['tables'][n]['entries']), check_table(J, n)
if __name__ == '__main__':
    import multiprocessing as mp
    J = json.load(open(sys.argv[1] if len(sys.argv) > 1 else os.path.join(ROOT, 'workspace', 's3_trig_tables.json'))); bad = check_misc(J); print('constants h, 1/h, bracket data:', bad or 'proved')
    with mp.Pool(7) as pool:
        for n, m, b in pool.map(work, [(J, n) for n in RANGE]): print(f'{n}: {m} entries, not proved: {len(b)}', b[:4] if b else ''); bad += b
    print('INTEGER TABLE PROOF', 'PASS' if not bad else 'FAIL'); sys.exit(1 if bad else 0)
