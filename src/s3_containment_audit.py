"""s3_containment_audit.py : 60-digit check of the compiled integer formulas (s3_charts.h) against F computed from its definition (perimeter, acos angles, exact kernel table; no factorisation).
At random points p inside random small boxes q of every chart: point enclosure, box enclosure and all four mean-value bounds (ridge modes: hull / H / Z / random) must be compatible with the true value,
and a point may only be reported "outside" if it is illegal or covered by another chart.   usage: s3_containment_audit.py [generator exe]; exit 0 iff no violation"""
import os, re, subprocess, sys
from multiprocessing import Pool
from mpmath import mp, mpf, pi, cos, sin, acos, floor
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); mp.dps = 60; ONE = 2**28; h = pi/8
t = open(os.path.join(ROOT, 'duet_verifier', 'proof', 'table.h')).read()
G = lambda n: [int(x) for x in re.findall(r'-?\d+', re.search(n+r'\[\d+\]\[9\]\s*=\s*\{(.*?)\};', t, re.S).group(1))]
VT, CT, RT = G('VT'), G('CT'), G('RT')
sys.path.insert(0, os.path.join(ROOT, 'src'))
from s3_int_mirror_verify import CONST
K_ = {k: mpf(v)/ONE for k, v in CONST.items()}
def k8(a, b, D):   # 8 V +- 2 (br C + br R) ; K = pi k8 / 48000 rad
    def cl(x, n): j = min(max(int(floor(x)), 0), n-1); return j, x-j
    (i, u), (j, v), (k, w) = cl(a, 4), cl(b, 4), cl(D, 8); L = lambda T, r, k, w: (1-w)*T[9*r+k]+w*T[9*r+k+1]
    r = (1-u)*((1-v)*L(VT, 5*i+j, k, w)+v*L(VT, 5*i+j+1, k, w))+u*((1-v)*L(VT, 5*i+5+j, k, w)+v*L(VT, 5*i+6+j, k, w))
    I, U, m = (3-i, 1-u, 1) if i > 1 else (i, u, 0); J, S, m2 = (3-j, 1-v, 1) if j > 1 else (j, v, 0)
    if m != m2: k, w = 7-k, 1-w
    e = (min(U, S)-U*S)*L(CT, 2*I+J, k, w)+(min(U, 1-S)-U*(1-S))*L(RT, 2*I+J, k, w)
    return 8*r+(-2*e if m != m2 else 2*e)
class Illegal(Exception): pass
def ang(o, p, q, sg):
    if min(p, q) <= 0: raise Illegal
    x = (sg*cos(h*o)-cos(h*p)*cos(h*q))/(sin(h*p)*sin(h*q))
    if abs(x) > 1+mpf(10)**-30: raise Illegal
    return acos(max(min(x, mpf(1)), mpf(-1)))/h
def F(a, b, c, sg): return 6000*(8-a-b-c)-k8(b, c, ang(a, b, c, sg))-k8(a, c, ang(b, a, c, sg))-k8(a, b, ang(c, a, b, sg))   # 6000 F/h
def vec(a, c, D): return acos(max(min(cos(h*a)*cos(h*c)+sin(h*a)*sin(h*c)*cos(h*D), mpf(1)), mpf(-1)))/h
def quot(reg, x):
    """-> (value, covered elsewhere?) ; raises Illegal"""
    x0, x1, x2 = x; A0, AC, A7, W0, W1, R0, S0, Q0, XF, AL = (K_[n] for n in ('A0', 'AC', 'A7', 'W0', 'W1', 'R0', 'S0', 'Q0', 'XF', 'AL'))
    if reg in (1, 11, 12):
        if reg == 1: b = x1; a = x0*b
        elif reg == 11: a = x0; b = 4-x1*a
        else: b = 4-x1; a = x0*x1
        if a <= 0 or x2 <= 0 or a > b: raise Illegal
        c = vec(a, b, 8-x2)
        if c > 4: raise Illegal
        return F(a, b, c, 1)/(a*x2), a <= A0 and x2 >= W1
    if reg == 2:
        a = x0; c = 4-x1*a
        if a <= 0 or x2 <= 0 or c < a: raise Illegal
        b = 8-vec(a, c, 8-x2)
        if b > 4 or b < a: raise Illegal
        return F(a, b, c, -1)/(a*x2), a <= A0 and x2 >= W1
    if reg in (3, 13, 14):
        if reg == 3: c = x1; a = x0*c
        elif reg == 13: a = x0; c = 4-x1*a
        else: c = 4-x1; a = x0*x1
        if a <= 0 or c < a: raise Illegal
        b = vec(a, c, x2)
        if b < c or b > 4: raise Illegal
        return F(a, b, c, 1)/a, a > A0 or ((b-c)/a <= S0 and 4-c <= Q0 and a <= AC) or (a >= A7 and 4-c <= R0)
    if reg == 4:
        a = x0; c = 4-x1*a
        if a <= 0: raise Illegal
        bv = vec(a, c, x2); b = 8-bv
        if b > 4: raise Illegal
        return F(a, b, c, -1)/a, ((bv-c)/a <= S0 and a <= AC) or (a >= A7 and 4-c <= R0 and 4-b <= R0)
    if reg == 7:
        r = x0; b = 4-r; c = 4-r*x1
        if r <= 0: raise Illegal
        av = vec(b, c, x2); a = min(av, 8-av)
        if (av <= 4) != (x2 <= 4): raise Illegal
        return F(a, b, c, 1 if av <= 4 else -1)/r, a <= A7 or a >= 4-XF
    if reg >= 15:
        a, b, c = x; sg = 1 if reg == 15 else -1
        if not 0 < a <= b <= c <= 4 or (c > a+b if sg > 0 else a+b+c < 8): raise Illegal
        C = ang(c, a, b, sg); B = ang(b, a, c, sg)
        return F(a, b, c, sg), a <= A0 or a >= 4-XF or b >= 4-R0 or C >= 8-W0 or (sg < 0 and a <= AL and B >= 8-W0)
    X, s, tt = x; tt = x2*X if reg == 9 else x2; Y = X*s; Z = Y*tt; sg = -1 if reg == 10 else 1
    if X <= 0 or s <= 0: raise Illegal
    if reg == 8 and sin(h*Z) < sin(h*X)*sin(h*Y): raise Illegal
    if reg == 9 and sin(h*Z) > sin(h*X)*sin(h*Y): raise Illegal
    return F(4-X, 4-Y, 4-Z, sg)/(4*X*Y), False
def one(l):
    p, a, b, m, q = [[int(y) for y in z.split()] for z in l.split('|')]; x = [mpf(y)/ONE for y in p[1:]]
    try: v, cov = quot(p[0], x)
    except Illegal: return 0, 0, 0, None
    bad = []; V = v*ONE; info = 0; tol = 0
    if p[0] == 3 and x[0]*x[1] > K_['A0']: return 0, 0, 0, None      # outside the contract a<=A0 of chart 3 (chart 3 claims nothing there; the formula itself needs a<=1 cell)
    if a[0] and not cov: bad.append('SKIP-POINT')
    if b[0] and not cov: bad.append('SKIP-BOX')
    if not a[1]: info = 1; bad += [] if a[2]-tol <= V <= a[3]+tol else ['POINT']
    if not b[1]: bad += [] if b[2] <= V <= b[3] else ['BOX']
    nm = 0
    for i, y in enumerate(m):
        if y > -2**62: nm += 1; bad += [] if y <= V else [f'MV{i}']
    return 1, info, nm, (l, mp.nstr(v, 15), bad) if bad else None
if __name__ == '__main__':
    exe = sys.argv[1] if len(sys.argv) > 1 else os.path.join(ROOT, 'workspace', 's3_run', 'bin', 's3_gen_certs.exe'); tot = 0
    with Pool(int(os.environ.get("S3J", "28"))) as P:
        for r in (1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16):
            L = subprocess.run([exe, str(r), '-t'], capture_output=True, text=True, check=True).stdout.strip().split('\n'); R = P.map(one, L, 50); bad = [x[3] for x in R if x[3]]; tot += len(bad)
            print(f'region {r:2d}: points {len(L)} legal {sum(x[0] for x in R)} informative {sum(x[1] for x in R)} mean-value bounds {sum(x[2] for x in R)} violations {len(bad)}', *bad[:3], sep='\n   ' if bad else ' ', flush=True)
    print('CONTAINMENT AUDIT', 'PASS' if tot == 0 else 'FAIL'); sys.exit(1 if tot else 0)
