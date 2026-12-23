"""s1_containment_audit.py : 70-digit check of the COMPILED normalised formulas (author's regions.h and the independent s1_regions.h).
F is evaluated directly from its definition (pi - perimeter - three kernel values, angles by acos) from the exact integer table: no factorisation is used.
For each random legal point: point enclosure and small-box enclosure must contain the true quotient, and no legal point may be skipped (except into a neighbouring chart).
usage: s1_containment_audit.py [points per region] ; exit 0 iff no violation"""
import os, re, subprocess, sys
from multiprocessing import Pool
from mpmath import mp, mpf, pi, cos, sin, acos, floor
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); BIN = os.path.join(ROOT, 'workspace', 's1_run', 'bin')
mp.dps = 70
t = open(os.path.join(ROOT, 'duet_verifier', 'proof', 'table.h')).read()
G = lambda n: [int(x) for x in re.findall(r'-?\d+', re.search(n + r'\[\d+\]\[9\]\s*=\s*\{(.*?)\};', t, re.S).group(1))]
VT, CT, RT = G('VT'), G('CT'), G('RT'); h = pi / 8
def K(a, b, D):
    def cl(x, n): x = x / h; j = min(max(int(floor(x)), 0), n - 1); return j, x - j
    (i, u), (j, v), (k, w) = cl(a, 4), cl(b, 4), cl(D, 8); L = lambda T, r, k, w: (1 - w) * T[9 * r + k] + w * T[9 * r + k + 1]
    r = (1 - u) * ((1 - v) * L(VT, 5 * i + j, k, w) + v * L(VT, 5 * i + j + 1, k, w)) + u * ((1 - v) * L(VT, 5 * i + 5 + j, k, w) + v * L(VT, 5 * i + 6 + j, k, w))
    I, U, m = (3 - i, 1 - u, 1) if i > 1 else (i, u, 0); J, S, m2 = (3 - j, 1 - v, 1) if j > 1 else (j, v, 0)
    if m != m2: k, w = 7 - k, 1 - w
    e = (min(U, S) - U * S) * L(CT, 2 * I + J, k, w) + (min(U, 1 - S) - U * (1 - S)) * L(RT, 2 * I + J, k, w)
    return pi * (r + (-e if m != m2 else e) / 4) / 6000
def F(a, b, c, sg):
    def f(o, p, q):
        x = (sg * cos(o) - cos(p) * cos(q)) / (sin(p) * sin(q))
        if abs(x) > 1 + mpf(10) ** -40: raise ValueError
        return acos(max(min(x, mpf(1)), mpf(-1)))
    return pi - a - b - c - K(b, c, f(a, b, c)) - K(a, c, f(b, a, c)) - K(a, b, f(c, a, b))
def vec(a, c, G): return acos(cos(a) * cos(c) + sin(a) * sin(c) * cos(G))
HP = pi / 2; AUTH = dict(w0=.38, w1=.38, a0=.1, ac=.1, al=1.2, r0=.04, s0=.14, q0=.14, xf=.4); COMP = dict(w0=.6, w1=.36, a0=.27, ac=.13, al=1.2, r0=.05, s0=.14, q0=.13, xf=.5)
def setcfg(k):
    global A0, S0, X0, Q0, AC, R0, W1
    A0, S0, X0, Q0, AC, R0, W1 = (mpf(k[n]) for n in ('a0', 's0', 'xf', 'q0', 'ac', 'r0', 'w1'))
setcfg(AUTH)
def quot(reg, x, cellunits):
    """-> (quotient, may_be_skipped) or None if x is not a legal point of the chart"""
    x0, x1, x2 = x; tiny = mpf(1) / 1024 if CFGOWN else mpf(10) ** -12; z = h if cellunits else mpf(1)
    if reg in (1, 11, 12):
        if reg == 1: b = x1 * z; a = x0 * b
        elif reg == 11: a = x0 * z; b = HP - x1 * a
        else: q = x1 * z; b = HP - q; a = x0 * q
        if a <= 0 or x2 <= 0 or b > HP or a > b * (1 + tiny): return None
        c = vec(a, b, pi - x2)
        if c > HP: return None
        return F(a, b, c, 1) / (a * x2), cellunits and a <= A0 * (1 + tiny) and x2 >= W1 * (1 - tiny)
    if reg == 2:
        a = x0 * z; c = HP - x1 * a
        if a <= 0 or x2 <= 0 or c < a: return None
        b = pi - vec(a, c, pi - x2)
        if b > HP or b < a: return None
        return F(a, b, c, -1) / (a * x2), cellunits and a <= A0 * (1 + tiny) and x2 >= W1 * (1 - tiny)
    if reg in (3, 13, 14):
        if reg == 3: c = x1 * z; a = x0 * c
        elif reg == 13: a = x0 * z; c = HP - x1 * a
        else: q = x1 * z; c = HP - q; a = x0 * q
        if a <= 0 or c < a: return None
        b = vec(a, c, x2)
        if b < c or b > HP: return None
        if reg == 3 and a > A0 * (1 + tiny): OUT.append((x, a > h)); return F(a, b, c, 1) / a, 'out'   # outside the contract a<=a0 of the region
        return F(a, b, c, 1) / a, (a > A0 * (1 - tiny)) or ((b - c) / a <= S0 * (1 + tiny) and HP - c <= Q0 * (1 + tiny) and a <= AC * (1 + tiny)) or (cellunits and a >= AC * (1 - tiny) and HP - c <= R0 * (1 + tiny))
    if reg == 4:
        a = x0 * z; c = HP - x1 * a
        if a <= 0: return None
        bv = vec(a, c, x2); b = pi - bv
        if b > HP: return None
        return F(a, b, c, -1) / a, ((bv - c) / a <= S0 * (1 + tiny) and a <= AC * (1 + tiny)) or (cellunits and a >= AC * (1 - tiny) and HP - c <= R0 * (1 + tiny) and HP - b <= R0 * (1 + tiny))
    if reg == 5:
        a, q = x0, x1; c = HP - q; b = c + a * x2
        if a <= 0 or b > HP: return None
        return (750 * F(a, b, c, 1) / a, x2, (HP - b) / h), False
    if reg == 6:
        a = x0; q = a * x2 * x1; r = a * x2 * (1 - x1)
        if a <= 0 or x2 <= 0: return None
        return (750 * F(a, HP - r, HP - q, -1) / a, x2), False
    if reg == 7:
        r = x0 * z; b = HP - r; c = HP - r * x1; A = x2 * z
        if r <= 0: return None
        av = vec(b, c, A); a = min(av, pi - av)
        return F(a, b, c, 1 if av <= HP else -1) / r, a <= AC * (1 + tiny) or a >= HP - X0 * h * (1 + tiny) or ((av <= HP) != (A <= HP))
    if reg >= 15:
        S = [y * h for y in x]; sg = 1 if reg == 15 else -1
        if not (0 < S[0] <= S[1] <= S[2] <= HP) or (S[2] > S[0] + S[1] if sg > 0 else sum(S) < pi): return None
        return F(*S, sg), True     # the discard rules of the exterior are audited by s1_coverage_audit.py
    X, s, tt = x0, x1, x2
    if reg == 9 and cellunits: tt = x2 * X      # own chart uses tau = Z/(XY)
    P, Q, R = X * h, X * s * h, X * s * tt * h; sg = -1 if reg == 10 else 1
    if X <= 0 or s <= 0: return None
    if reg == 8 and sin(R) < sin(P) * sin(Q): return None
    if reg == 9 and sin(R) > sin(P) * sin(Q): return None
    return 6000 * F(HP - P, HP - Q, HP - R, sg) / (pi * X * X * s), False
OUT = []; CFGOWN = False; fx = float.fromhex
def job(arg):
    global CFGOWN
    who, reg, n, seed = arg; own = who != 'author'; CFGOWN = own; K_ = COMP if who == 'own-compressed' else AUTH; setcfg(K_)
    cmd = [os.path.join(BIN, 's1_verify.exe'), str(reg), '-t'] + [y for a, b in K_.items() for y in ('-' + a, str(b))] if own else [os.path.join(BIN, 's1_dump_author.exe'), str(reg), str(seed), str(n)]
    out = subprocess.run(cmd, capture_output=True, text=True).stdout.strip().split('\n')[:n]
    legal = inf = 0; oc = [0, 0]; bad = []; mn = None; wmax = 0.0
    for l in out:
        p, q, r = [y.split() for y in l.split('|')]; x = [mpf(fx(y)) for y in p[1:]]
        try: z = quot(reg, x, own)
        except ValueError: continue
        if z is None: continue
        v, may = z
        if may == 'out':
            if not own and not int(q[0]):
                lo, hi = fx(q[1]), fx(q[2])
                if not lo <= v <= hi:
                    oc[0] += 1; oc[1] += bool(OUT[-1][1])
            continue
        legal += 1
        if reg in (5, 6):
            if own: continue
            if reg == 5: v, s1, u = v; lo = mpf(fx(q[1])) * s1 + mpf(fx(q[3])) * u; lb = mpf(fx(r[1])) * s1 + mpf(fx(r[3])) * u
            else: v, dl = v; lo = mpf(fx(q[1])) * dl; lb = mpf(fx(r[1])) * dl
            inf += 1
            if not (v >= lo and v >= lb): bad.append((l, mp.nstr(v, 15)))
            continue
        mn = v if mn is None else min(mn, v); res = []
        if own:
            if int(q[0]) and not may: res.append('SKIP-POINT')
            if int(r[0]) and not may: res.append('SKIP-BOX')
            if not int(q[0]) and not int(q[1]): lo, hi = fx(q[2]), fx(q[3]); inf += 1; res += [] if lo <= v <= hi else ['POINT']; wmax = max(wmax, min(hi - lo, 1e9)) if hi - lo < 1e-3 else wmax
            if not int(r[0]) and not int(r[1]): lo, hi, mv = map(fx, r[2:5]); res += [] if lo <= v <= hi else ['BOX']; res += [] if mv <= v else ['MEANVALUE']
        else:
            if int(q[0]) and not may: res.append('SKIP-POINT')
            if int(r[0]) and not may: res.append('SKIP-BOX')
            if not int(q[0]): lo, hi = fx(q[1]), fx(q[2]); inf += lo > -1e300; res += [] if lo <= v <= hi else ['POINT']
            if not int(r[0]): lo, hi = fx(r[1]), fx(r[2]); res += [] if lo <= v <= hi else ['BOX']
        if res: bad.append((l, mp.nstr(v, 20), res))
    return who, reg, legal, inf, len(bad), bad[:3], None if mn is None else float(mn), oc
if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 2500; tasks = [(w, r, n, 1) for w in ('own-authorradii', 'own-compressed') for r in range(1, 17) if r not in (5, 6)]
    tasks += [('author', r, max(200, n // 4), s) for r in range(1, 15) for s in range(4)]
    with Pool(22) as P: R = P.map(job, tasks, chunksize=1)
    agg = {}
    oo = [0, 0]
    for who, r, lg, inf, nb, bad, mn, oc in R:
        oo[0] += oc[0]; oo[1] += oc[1]
        a = agg.setdefault((who, r), [0, 0, 0, [], None]); a[0] += lg; a[1] += inf; a[2] += nb; a[3] += bad; a[4] = mn if a[4] is None else (a[4] if mn is None else min(a[4], mn))
    tot = 0
    for (who, r), a in sorted(agg.items()): tot += a[2]; print(f'{who:15s} region {r:2d}: legal {a[0]:6d} informative {a[1]:6d} violations {a[2]} smallest true quotient {a[4]}', *a[3][:2], sep='\n      ' if a[3] else ' ')
    print(f'author region 3 evaluated OUTSIDE its contract a<=a0: {oo[0]} misses, of which {oo[1]} have a>pi/8 (formula Dq needs a<=pi/8)')
    tot += oo[0] - oo[1]
    print('CONTAINMENT AUDIT', 'PASS' if tot == 0 else 'FAIL', 'violations', tot); sys.exit(0 if tot == 0 else 1)
