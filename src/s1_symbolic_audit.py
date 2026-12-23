"""s1_symbolic_audit.py : exact re-derivation of every algebraic / trigonometric step behind regions.h (all 14 regions), from table.h only.
Every kernel statement is checked as a POLYNOMIAL identity on every cell and every branch of every min; every trig statement as an identity modulo sin^2+cos^2=1.
exit 0 iff all hold"""
import os, re, sys, itertools, time
from fractions import Fraction as Fr
from collections import defaultdict
import sympy as sp
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); T0 = time.time()
txt = open(os.path.join(ROOT, 'duet_verifier', 'proof', 'table.h')).read()
def grab(n, rows):
    v = [int(x) for x in re.findall(r'-?\d+', re.search(n + r'\[\d+\]\[9\]\s*=\s*\{(.*?)\};', txt, re.S).group(1))]; assert len(v) == 9 * rows; return [v[9 * i:9 * i + 9] for i in range(rows)]
VT, CT, RT = grab('VT', 25), grab('CT', 4), grab('RT', 4)
N = defaultdict(int); FAIL = []
def chk(tag, c, info=''):
    N[tag] += 1
    if not c: FAIL.append((tag, info))
# --- tiny exact polynomial ring  {exponent tuple in variables XS : Fraction}
XS = 'uvwptsxyz'; NV = len(XS)
class P:
    __slots__ = ('d',)
    def __init__(s, d=None): s.d = d or {}
    @staticmethod
    def of(x): return x if isinstance(x, P) else P({(0,) * NV: Fr(x)} if x else {})
    def __add__(a, b):
        b = P.of(b); r = dict(a.d)
        for k, v in b.d.items():
            t = r.get(k, 0) + v
            if t: r[k] = t
            else: r.pop(k, None)
        return P(r)
    __radd__ = __add__
    def __neg__(a): return P({k: -v for k, v in a.d.items()})
    def __sub__(a, b): return a + (-P.of(b))
    def __rsub__(a, b): return P.of(b) - a
    def __mul__(a, b):
        b = P.of(b); r = {}
        for k, v in a.d.items():
            for l, z in b.d.items():
                m = tuple(i + j for i, j in zip(k, l)); t = r.get(m, 0) + v * z
                if t: r[m] = t
                else: r.pop(m, None)
        return P(r)
    __rmul__ = __mul__
    def __truediv__(a, c): return a * Fr(1, c) if isinstance(c, int) else a * (1 / Fr(c))
    def __eq__(a, b): return a.d == P.of(b).d
    def sub(a, **kw):
        r = P()
        for k, v in a.d.items():
            t = P({tuple(0 if XS[i] in kw else e for i, e in enumerate(k)): v})
            for n, q in kw.items():
                for _ in range(k[XS.index(n)]): t = t * q
            r = r + t
        return r
    def diff(a, n):
        i = XS.index(n); return P({k[:i] + (k[i] - 1,) + k[i + 1:]: v * k[i] for k, v in a.d.items() if k[i]})
    def __repr__(a): return str({''.join(x * e for x, e in zip(XS, k)): str(v) for k, v in a.d.items()})
X_ = {n: P({tuple(int(i == j) for j in range(NV)): Fr(1)}) for i, n in enumerate(XS)}; u, v, w, p, t, s, x, y, z = (X_[c] for c in XS)
lin = lambda T, k, q: (1 - q) * T[k] + q * T[k + 1]
def loc(i, q): return (1 - q, 3 - i, True) if i > 1 else (q, i, False)
def Kp(i, j, k, a, b, c, m1, m2):  # 6000 K/pi on cell (i,j,k), local coordinates a,b,c ; m1: U<=S , m2: U<=1-S
    U, I, f = loc(i, a); S, J, g = loc(j, b); r = (1 - a) * ((1 - b) * lin(VT[5*i+j], k, c) + b * lin(VT[5*i+j+1], k, c)) + a * ((1 - b) * lin(VT[5*i+5+j], k, c) + b * lin(VT[5*i+6+j], k, c))
    b1 = (U if m1 else S) - U * S; b2 = (U if m2 else 1 - S) - U * (1 - S); kk, q = (7 - k, 1 - c) if f != g else (k, c)
    e = (b1 * lin(CT[2*I+J], kk, q) + b2 * lin(RT[2*I+J], kk, q)) / 4; return r - e if f != g else r + e
BR = list(itertools.product((True, False), repeat=2)); tb = [0, -96, 0, 96, 0]   # 6000 tau/pi at nodes: -2/125*6000 = -96
CELLS = list(itertools.product(range(4), range(4)))
# ---------- A. kernel facts
for i, j in CELLS:
    for k in range(7): [chk('K continuous across Delta nodes', Kp(i, j, k, u, v, P.of(1), *b) == Kp(i, j, k + 1, u, v, P.of(0), *b)) for b in BR]
for i in range(3):   # br vanishes at U in {0,1} (with the active branch), so K at a node is the V-interpolant
    for j in range(4):
        for k in range(8):
            for q in (Fr(1, 7), Fr(2, 5), Fr(3, 5), Fr(6, 7)):
                br = lambda U, S: (U <= S, U <= 1 - S); val = lambda ii, a: Kp(ii, j, k, P.of(a), P.of(q), w, *br(loc(ii, Fr(a))[0], loc(j, q)[0]))
                chk('K continuous across alpha nodes (bilinear in v: 4 points)', val(i, 1) == val(i + 1, 0)); 
                S, J, g = loc(j, q); chk('K symmetric (exact values)', all(Kp(i, j, k, P.of(a), P.of(q), w, *br(loc(i, a)[0], S)) == Kp(j, i, k, P.of(q), P.of(a), w, S <= loc(i, a)[0], S <= 1 - loc(i, a)[0]) for a in (Fr(1, 3), Fr(3, 4))))
# I1..I5: on every cell, on each of the four triangles cut by the two diagonals (br is polynomial there), compare polynomials.
tau = lambda i, q: (1 - q) * tb[i] + q * tb[i + 1]
def tauabs(n, q):  # tau at the signed point n+q cells (q polynomial), n integer cell index with 0<=q<=1 there ; tau(-x)=tau(x)=tau(8-x)
    n8 = n % 16; f = lambda m: tb[m if m <= 4 else 8 - m] if m <= 8 else f(16 - m); return (1 - q) * f(n8) + q * f(n8 + 1 if n8 < 15 else 0)
for i, j in CELLS:
    fi, fj = i > 1, j > 1
    for lo_, up in BR:  # lo_: v<=u ; up: u+v<=1
        def branch(b):  # U<=S in terms of u,v
            U = (1 - b[0]) if fi else b[0]; S = (1 - b[1]) if fj else b[1]; return U <= S, U <= 1 - S
        pt = {(True, True): (Fr(1, 2), Fr(1, 4)), (True, False): (Fr(3, 4), Fr(1, 2)), (False, True): (Fr(1, 4), Fr(1, 2)), (False, False): (Fr(1, 2), Fr(3, 4))}[(lo_, up)]; b = branch(pt)
        d = i - j; dif = (u - v) if lo_ else (v - u); sg = 1 if (d > 0 or (d == 0 and lo_)) else -1; ab = sg * (P.of(d) + u - v)   # |alpha-beta| in cells
        nn = (d if lo_ else d - 1); td = tauabs(nn, (u - v) if lo_ else (1 + u - v))
        chk('I1: K(a,b,0)', Kp(i, j, 0, u, v, P.of(0), *b) == 2000 - 750 * ab - (tau(i, u) + tau(j, v)) / 2 + td, (i, j, lo_, up))
        S_ = i + j; big = S_ > 4 or (S_ == 4) or (S_ == 3 and not up); summ = P.of(S_) + u + v; th = 8 - summ if big else summ; ns = S_ if up else S_ + 1; ts = tauabs(ns, u + v if up else u + v - 1)
        chk('I2: K(a,b,pi)', Kp(i, j, 7, u, v, P.of(1), *b) == 2000 - 750 * th - (tau(i, u) + tau(j, v)) / 2 + ts, (i, j, lo_, up))
for j in range(4):
    for k in range(8):
        for b in BR: 
            if b[0]: chk('I3: K(0,c,D)=pi/3-c+tau(c)/2', Kp(0, j, k, P.of(0), v, w, True, True) == 2000 - 750 * (j + v) + tau(j, v) / 2)
        th = (k + w) if k < 4 else (8 - k - w); tt = tau(k, w) if k < 4 else tau(7 - k, 1 - w); chk('I4: K(90,90,D)=pi/3-D-2tau', Kp(3, 3, k, P.of(1), P.of(1), w, True, True) == 2000 - 750 * th - 2 * tt)
    chk('I5: K(90,c,90)=-pi/6+tau(c)', Kp(3, j, 4, P.of(1), v, P.of(0), True, True) == -1000 + tau(j, v)); 
    for k in range(8): chk('K(90,c,D)=K(90,c,180-D)', Kp(3, j, k, P.of(1), v, w, True, True) == Kp(3, j, 7 - k, P.of(1), v, 1 - w, True, True))
# ---------- B. slope(), Xav(), Dq(), nodeE, Ex  (ker.h / regions.h), all cells, all branches.   d/dDelta: pi/h=8
DV = lambda a, b, k: VT[5*a+b][k+1] - VT[5*a+b][k]
for i, j in CELLS:
    U, I, f = loc(i, u); S, J, g = loc(j, v)
    for k in range(8):
        q = 7 - k if f != g else k; dC = CT[2*I+J][q+1] - CT[2*I+J][q]; dR = RT[2*I+J][q+1] - RT[2*I+J][q]
        for m1, m2 in BR:
            true = 8 * Kp(i, j, k, u, v, w, m1, m2).diff('w'); br1 = (U * (1 - S)) if m1 else (S * (1 - U)); br2 = (U * S) if m2 else ((1 - S) * (1 - U))
            code = 8 * ((1 - u) * ((1 - v) * DV(i, j, k) + v * DV(i, j + 1, k)) + u * ((1 - v) * DV(i + 1, j, k) + v * DV(i + 1, j + 1, k))) + 2 * (br1 * dC + br2 * dR)
            chk('slope(): dK/dDelta', code == true, (i, j, k, m1, m2))
            if j == 0:  # normalised: code*c with c=v h.  b1*v = min(ratio*(1-v),1-U)*v with ratio*v=U ; b2*v = min(U v,(1-v)(1-U))
                b1v = U * (1 - v) if m1 else (1 - U) * v; b2v = U * v if m2 else (1 - v) * (1 - U)
                chk('slope(norm): dK/dDelta = c * code', 8 * v * ((1 - u) * DV(i, 1, k) + u * DV(i + 1, 1, k)) + 2 * (b1v * dC + b2v * dR) == true, (i, k)); chk('slope(norm): DV(.,0)=0', DV(i, 0, k) == 0 and DV(i + 1, 0, k) == 0)
            if i == 0:  # Dq: U = a/h
                sm = f != g; Cc, Rc = CT[J], RT[J]; w1, kk = (1 - w, 7 - k) if g else (w, k); V = (1 - v) * (lin(VT[5+j], k, w) - VT[j][0]) + v * (lin(VT[6+j], k, w) - VT[j+1][0])
                b1U = u * (1 - S) if m1 else S * (1 - u); b2U = u * S if m2 else (1 - S) * (1 - u); e = 2 * (b1U * lin(Cc, kk, w1) + b2U * lin(Rc, kk, w1))
                chk('Dq(): [K(a,c,B)-K(0,c)] = a * code', 8 * u * V + (-e if g else e) == 8 * (Kp(0, j, k, u, v, w, m1, m2) - Kp(0, j, k, P.of(0), v, w, True, True)), (j, k)); chk('V0j constant in Delta', len(set(VT[j])) == 1 and len(set(VT[j+1])) == 1)
# nodeE: alpha = 4-U cells (cell 3, u=1-U) at Delta=90 (k=4,w=0): variable p=U
for j in range(4):
    S, J, g = loc(j, v)
    for m1, m2 in BR:
        V = p * ((1 - v) * (VT[15+j][4] - VT[20+j][4]) + v * (VT[16+j][4] - VT[21+j][4])); b1 = p * (1 - S) if m1 else S * (1 - p); b2 = p * S if m2 else (1 - S) * (1 - p); e = (b1 * CT[J][4] + b2 * RT[J][4]) / 4
        for k, ww in ((4, 0), (3, 1)): chk('nodeE: K(90-U,a,90)-K(90,a,90)', V + (e if g else -e) == Kp(3, j, k, 1 - p, v, P.of(ww), m1, m2) - Kp(3, j, k, P.of(1), v, P.of(ww), True, True), (j, k))
# Ex: alpha=4-p, beta=4-t cells
for k in range(8):
    L = lambda r, T=VT: lin(T[r], k, w)
    for m1, m2 in BR:
        e = (L(19) - L(24)) * (p + t) + (L(18) - 2 * L(19) + L(24)) * p * t + ((p * (1 - t) if m1 else t * (1 - p)) * L(0, CT) + (p * t if m2 else (1 - p) * (1 - t)) * L(0, RT)) / 4
        chk('Ex: K(90-r,90-q,A)-K(90,90,A)', e == Kp(3, 3, k, 1 - p, 1 - t, w, m1, m2) - Kp(3, 3, k, P.of(1), P.of(1), w, True, True), k)
chk('tsl slopes', [(tb[min(k+1, 8-k-1)] - tb[min(k, 8-k)]) // 96 for k in range(8)] == [-1, 1, 1, -1, 1, -1, -1, 1]); chk('|tau slope| = 16/125 = 96*8/6000', Fr(96 * 8, 6000) == Fr(16, 125))
# ---------- C. frame polynomial (C4) : sides 90 - x,y,z cells with x>=y>=z, x+y<=1 ; angle at each vertex 90 -/+ D cells
def Kf(a, b, D, below):  # a>=b distances ; 6000K/pi in cell 3 (below 90) or 4 ; br(a,b)=b(1-a), br(a,1-b)=a b
    k, ww = (3, 1 - D) if below else (4, D); return Kp(3, 3, k, 1 - a, 1 - b, ww, False, True)
p1, p2, p3 = p, t, s
for sg, zs in ((1, 1), (1, -1), (-1, 1)):
    bx = sg > 0; bz = sg > 0 and zs > 0
    F = 6000 - 750 * (12 - x - y - z) - Kf(y, z, p1, bx) - Kf(x, z, p2, bx) - Kf(x, y, p3, bz)
    k1, k2 = (Fr(351, 2), 333) if bx else (24, -213); k3, k4 = (Fr(351, 2), 333) if bz else (24, -213)
    code = 558 * (x + y + z - p1 - p2 - p3) + 140 * (p1 * (y + z) + p2 * (x + z) + p3 * (x + y)) - y * z * (46 + k1 * p1) - x * z * (46 + k1 * p2) - x * y * (46 + k3 * p3) - k2 * (p1 * z + p2 * z) - k4 * p3 * y
    chk('C4: (6000/pi)F polynomial', F == code, (sg, zs))
# ---------- D. clusters.  type +: b=90-p, c=90-t cells (p=U<=t=W), a=s cells, A=x cells (rho s), N_B=y, N_C=z
def Ks(Wv, ang, below, mS):  # K(a, 90-W, 90 -/+ ang), a=s cells ; mS: a<=W
    k, ww = (3, 1 - ang) if below else (4, ang); return Kp(0, 3, k, s, 1 - Wv, ww, mS, True)
for mB in (True, False):
    for mC in (True, False):
        for Bbelow in (True, False):
            F = 6000 - 750 * (s + 8 - p - t) - Kp(3, 3, 0, 1 - p, 1 - t, x, True, True) - Ks(t, y, Bbelow, mB) - Ks(p, z, True, mC)
            sB, sC = (s if mB else t), (s if mC else p)
            claim = 846 * (t - p) + 558 * (x - s) + x * (Fr(67, 2) * p - 140 * (t - p) - 133 * p * t) + s * 46 * (p + t) - 140 * s * (y + z)
            rem = (24 * s * t * y - 213 * sB * y if Bbelow else Fr(351, 2) * s * t * y + 333 * sB * y) + 24 * s * p * z - 213 * sC * z
            chk('C5p: 750F = [846,558,33.5,-140,-133,46,-140] + (>=0) - 213 min() N', F == claim + rem, (mB, mC, Bbelow))
        for mm in (True, False):
            F = 6000 - 750 * (s + 8 - p - t) - Kp(3, 3, 7, 1 - p, 1 - t, 1 - x, mm, True) - Ks(t, y, False, mB) - Ks(p, z, False, mC); sB, sC = (s if mB else t), (s if mC else p); m = p if mm else t
            claim = 846 * (t + p) + 558 * (x - s) - 140 * x * (p + t) - 76 * x * p * t + 46 * s * (p + t) - 140 * s * (y + z); rem = 102 * x * m + Fr(351, 2) * s * (t * y + p * z) + 333 * (sB * y + sC * z)
            chk('C5m: 750F = [846,558,-140,-76,46,-140] + (>=0)', F == claim + rem, (mB, mC, mm))
# ---------- E. bookkeeping of the base terms (tau an arbitrary function)
a, b, c, e, pi_ = sp.symbols('a b c e pi'); T = sp.Function('T'); th3 = pi_ / 3
K0 = lambda P_, Q_, d: th3 - d - (T(P_) + T(Q_)) / 2 + T(d); Kpi = lambda P_, Q_, th: th3 - th - (T(P_) + T(Q_)) / 2 + T(th); Kz = lambda C_: th3 - C_ + T(C_) / 2
z0 = lambda ex: sp.simplify(sp.expand(ex)) == 0
cc = a + b - e
for th, ex in ((a + b, 0), (pi_ - a - b, 2 * (a + b - pi_ / 2))):
    F = pi_ - a - b - cc - K0(b, cc, sp.expand(cc - b)) - K0(a, cc, sp.expand(cc - a)) - Kpi(a, b, th); chk('C1 base: -e-2(a+b-pi/2)^+ + tau differences', z0(F - (-e - ex + T(a) + T(b) + T(cc) - T(a - e) - T(b - e) - T(th))))
bb = pi_ - a - c + e
F = pi_ - a - bb - c - Kpi(bb, c, sp.expand(pi_ - bb - c)) - Kpi(a, c, sp.expand(pi_ - a - c)) - Kpi(a, bb, sp.expand(pi_ - a - bb)); chk('C1m base: -3e + tau differences', z0(F - (-3 * e + T(a) + T(bb) + T(c) - T(a - e) - T(sp.expand(bb - e)) - T(c - e))))
d_ = sp.Symbol('d'); chk('C2 base: (b-c)-a-tau(b-c)', z0(pi_ - a - (c + d_) - c - K0(c + d_, c, d_) - Kz(c) - Kz(c + d_) - (d_ - a - T(d_)))); b2 = pi_ - c - d_; chk('C2m base: (pi-b-c)-a-tau', z0(pi_ - a - b2 - c - Kpi(b2, c, d_) - Kz(c) - Kz(b2) - (d_ - a - T(d_))))
r, q_ = sp.symbols('r q'); tA = sp.Symbol('tA'); K99 = lambda D: th3 - D - 2 * T(D); K9c9 = lambda C_: -pi_ / 6 + T(C_); chk('C3 base: r+q+(tA-a)+2(tau(tA)-tau(a))', z0(pi_ - a - (pi_ - r - q_) - K99(tA) - 2 * K9c9(a) - (r + q_ + tA - a + 2 * T(tA) - 2 * T(a))))
# ---------- F. trigonometry, modulo s^2+c^2=1
A_, B_, W, Q, R = sp.symbols('A B W Q R', real=True); S, Co = sp.sin, sp.cos
def tz(ex):
    ex = sp.expand(sp.expand_trig(ex)); vs = sorted({f.args[0] for f in ex.atoms(sp.sin, sp.cos)}, key=str); m = {}
    for g in vs: m[S(g)] = sp.Symbol('s_' + str(g)); m[Co(g)] = sp.Symbol('c_' + str(g))
    ex = sp.expand(ex.subs(m)); 
    for g in vs: ex = sp.rem(ex, m[S(g)]**2 + m[Co(g)]**2 - 1, m[S(g)]) if ex.has(m[S(g)]) else ex
    return sp.expand(ex) == 0
half = lambda x_: 2 * S(x_ / 2)**2
def hz(ex):  # uses half angles: replace everything by half-angle symbols
    return tz(ex.subs({v_: 2 * sp.Symbol(str(v_) + 'h', real=True) for v_ in ex.free_symbols}, simultaneous=True))
cc_ = Co(a) * Co(b) - S(a) * S(b) * Co(W)     # cos of the side opposite the angle pi-W
trig = {
 'C1: cos c-cos(a+b)=2 sin a sin b sin^2(w/2)': cc_ - Co(a + b) - S(a) * S(b) * half(W), 'C1/C1m: cos(s-e)-cos s=2 sin(s-e/2) sin(e/2)': Co(A_ - e) - Co(A_) - 2 * S(A_ - e / 2) * S(e / 2),
 'C1: sin c cosA * sin b = cos a - cos b cos c': (Co(a) * S(b) + S(a) * Co(b) * Co(W)) * S(b) - (Co(a) - Co(b) * cc_), 'C1: sin c cosB * sin a = cos b - cos a cos c': (Co(b) * S(a) + S(b) * Co(a) * Co(W)) * S(a) - (Co(b) - Co(a) * cc_),
 'C1: sin^2 c = (sin a sin w)^2+d1^2': 1 - cc_**2 - (S(a) * S(W))**2 - (Co(a) * S(b) + S(a) * Co(b) * Co(W))**2}
bv = Co(a) * Co(c) + S(a) * S(c) * Co(B_)
trig.update({'C2: cos b-cos c=-2cos c sin^2(a/2)+sin a sin c cosB': bv - Co(c) + Co(c) * half(a) - S(a) * S(c) * Co(B_), 'C2: cos c-cos b=2 sin((b+c)/2) sin((b-c)/2)': Co(c) - Co(b) - 2 * S((b + c) / 2) * S((b - c) / 2),
 'C2: sin b cosA * sin c': (Co(a) * S(c) - S(a) * Co(c) * Co(B_)) * S(c) - (Co(a) - bv * Co(c)), 'C2: sin b cosC * sin a': (Co(c) * S(a) - S(c) * Co(a) * Co(B_)) * S(a) - (Co(c) - bv * Co(a)), 'C2: sin^2 b': 1 - bv**2 - (S(c) * S(B_))**2 - (Co(c) * S(a) - S(c) * Co(a) * Co(B_))**2,
 'own: tan((x-y)/2)(sin x+sin y)=cos y-cos x': S((b - c) / 2) * (S(b) + S(c)) - (Co(c) - Co(b)) * Co((b - c) / 2)})
av = S(R) * S(Q) + Co(R) * Co(Q) * Co(A_)
trig.update({'C3: rho^2 N = cosA-cos a': Co(A_) * (half(R) + Co(R) * half(Q)) - S(R) * S(Q) - (Co(A_) - av), 'C3: cot at far vertex (side r)': (S(Q) * Co(R) - Co(Q) * S(R) * Co(A_)) * Co(R) - (S(Q) - av * S(R)), 'C3: cot at far vertex (side q)': (S(R) * Co(Q) - Co(R) * S(Q) * Co(A_)) * Co(Q) - (S(R) - av * S(Q)),
 'C3: sin^2 a': 1 - av**2 - (Co(Q) * S(A_))**2 - (S(Q) * Co(R) - Co(Q) * S(R) * Co(A_))**2, 'C4: 1-cosQ cosR=(1-cosQ)+cosQ(1-cosR)': half(Q) + Co(Q) * half(R) - (1 - Co(Q) * Co(R)),
 'C5: 2 sin b sin c sin^2(A/2)=cos(b-c)-cos a': (S(b) * S(c) * half(A_)) - (Co(b - c) - (Co(b) * Co(c) + S(b) * S(c) * Co(A_))),
 'C5: (cosB+cosC) sin a cos q cos r = sin(q+r)(cos(q-r)-cos a)': (S(R) - Co(a) * S(Q)) * Co(R) + (S(Q) - Co(a) * S(R)) * Co(Q) - S(Q + R) * (Co(Q - R) - Co(a)), 'C5: 1-cos a = tan(a/2) sin a': half(a) * Co(a / 2) - S(a / 2) * S(a)})
for n, ex in trig.items(): chk('trig ' + n, hz(ex))
# negative controls: the checker must reject wrong statements
chk('negative control (trig)', not hz(cc_ - Co(a + b) + S(a) * S(b) * half(W))); chk('negative control (kernel)', not (Kp(3, 3, 3, u, v, w, True, True) == Kp(3, 3, 3, u, v, w, False, True)))
for t_, n in N.items(): print(f'{n:6d}  {t_}', 'ok' if not any(f[0] == t_ for f in FAIL) else 'FAIL')
print('SYMBOLIC AUDIT', 'PASS' if not FAIL else 'FAIL', sum(N.values()), 'exact identities', round(time.time() - T0, 1), 's'); [print('  ', f) for f in FAIL[:12]]; sys.exit(1 if FAIL else 0)
