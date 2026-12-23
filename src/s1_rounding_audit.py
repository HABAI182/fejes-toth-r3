"""s1_rounding_audit.py : (1) proof-by-exact-arithmetic that the padding of iv.h is sound for IEEE-754, (2) measured worst libm error on THIS machine vs the 1e-14 / 1e-12 pads,
(3) exact check of all constants, (4) 60-digit check of the independent primitives in s1_iv.h.  exit 0 iff all pass"""
import math, os, random, subprocess, sys
from fractions import Fraction as Fr
from multiprocessing import Pool
from mpmath import mp, mpf
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); BIN = os.path.join(ROOT, 'workspace', 's1_run', 'bin'); mp.dps = 60
ok = True
def chk(name, c):
    global ok; ok &= bool(c); print(('PASS ' if c else 'FAIL ') + name)
def exact_part():
    u = Fr(1, 2**53); p = Fr(1, 2**51); eta = Fr(1, 2**1075); tiny = Fr(10)**-300 * (1 - Fr(1, 2**50))
    # dn(r): exact x, r = x(1+e1)+t1 ; q=|r|p is exact or subnormal (error eta) ; v1=(r-q)(1+e2) ; v=(v1-1e-300)(1+e3)+t3 ; claim v<=x.
    # normal range, x>=0 (x<0 symmetric):  v <= [x(1+u)(1-p)](1+u)^2 + small  -> need (1+u)^3 (1-p) < 1 ; |x| branch for x<0: |v| >= |x|(1-u)(1+p)(1-u)^2 > |x|
    chk('padding upper side: (1+u)^3 (1-4u) < 1, slack %.3g u' % float((1 - (1 + u)**3 * (1 - p)) / u), (1 + u)**3 * (1 - p) < 1)
    chk('padding lower side: (1-u)^3 (1+4u) > 1, slack %.3g u' % float(((1 - u)**3 * (1 + p) - 1) / u), (1 - u)**3 * (1 + p) > 1)
    chk('subnormal range: 4 half-ulp-of-subnormal errors < 1e-300', 8 * eta < tiny)
    # constants
    C = lambda x: mpf(x); f = lambda s: mpf(float(s))
    chk('PI encloses pi', f('3.141592653589793') < mp.pi < f('3.1415926535897936')); chk('HPI encloses pi/2', f('1.5707963267948966') < mp.pi / 2 < f('1.5707963267948968'))
    chk('H encloses pi/8', f('0.39269908169872414') < mp.pi / 8 < f('0.3926990816987242')); chk('CW=0.9286647 > cos(0.38)', f('0.9286647') > mp.cos(f('0.38')))
    chk('domain: QUP=1.4308 > pi/2-0.14', f('1.4308') > mp.pi / 2 - f('0.14')); chk('domain: 2.7616 > pi-0.38', f('2.7616') > mp.pi - f('0.38'))
    chk('domain 4: B>=1.5707963267948966 is below pi/2', f('1.5707963267948966') < mp.pi / 2)
    chk('chart 11: atan(tan(.14)/cos(.38)) < 0.2', mp.atan(mp.tan(f('0.14')) / mp.cos(f('0.38'))) < f('0.2'))
    lo7 = 2 * mp.asin(mp.sqrt(mp.sin(f('0.05'))**2 - mp.sin(f('0.04'))**2)); chk('region 7: A-range 0.059 <= %s and pi-that <= 3.0826' % mp.nstr(lo7, 6), lo7 > f('0.059') and mp.pi - lo7 < f('3.0826'))
    chk('regions 3,13,14: B >= pi/3 > 1.0', mp.pi / 3 > 1); chk('frame: sin(pi/8) > 0.38, 2*0.4<=1', mp.sin(mp.pi / 8) > f('0.38')); chk('h > a0: small side lies in cell 0', mp.pi / 8 > f('0.1') and mp.pi / 8 > f('0.14'))
    chk('own constant 2.546479089470326 >= 8/pi', f('2.546479089470326') > 8 / mp.pi)
    # Taylor branches of iv.h
    x = f('1e-3'); chk('iv.h Taylor branches: sinc x^4/120, atanq y^4/5, asinq (3/40) y^4(1+..) all < 1e-12/2', x**4 / 120 < f('5e-13') and x**4 / 5 < f('5e-13') and x**4 * f('0.08') < f('5e-13'))
F2 = {'sin': (math.sin, mp.sin), 'cos': (math.cos, mp.cos), 'atan': (math.atan, mp.atan), 'asin': (math.asin, mp.asin), 'acos': (math.acos, mp.acos), 'atan2': (math.atan2, mp.atan2)}
def lib(a):
    n, seed = a; r = random.Random(seed); w = 0; wu = 0; g, m = F2[n]
    for _ in range(12000):
        if n in ('sin', 'cos'): A = (r.uniform(-3.2, 3.2),)
        elif n == 'atan': A = (r.uniform(0, 5) * 10**r.uniform(-4, 4),)
        elif n == 'atan2': A = (r.uniform(0, 1) * 10**r.uniform(-6, 0), r.uniform(-1, 1) * 10**r.uniform(-6, 0))
        else: A = (r.uniform(-1, 1) if r.random() < .6 else 1 - 10**r.uniform(-15, 0),)
        y = g(*A); z = m(*map(mpf, A)); e = abs(mpf(y) - z); w = max(w, e); wu = max(wu, e / mpf(math.ulp(y)))
    return n, float(w), float(wu)
def prim(bits):
    out = subprocess.run([os.path.join(BIN, 's1_primtest.exe')] + ([str(bits)] if bits else []), capture_output=True, text=True).stdout.split('\n'); bad = 0; n = 0; wid = {}
    S = lambda t: mp.sin(mp.sqrt(t)) / mp.sqrt(t); T = lambda t: mp.atan(mp.sqrt(t)) / mp.sqrt(t); N = lambda t: mp.asin(mp.sqrt(t)) / mp.sqrt(t)
    d1 = {'dS': lambda t: (mp.cos(mp.sqrt(t)) - S(t)) / (2 * t), 'dT': lambda t: (1 / (1 + t) - T(t)) / (2 * t), 'dN': lambda t: (1 / mp.sqrt(1 - t) - N(t)) / (2 * t)}
    pf = {'add': lambda x, y: x + y, 'mul': lambda x, y: x * y, 'div': lambda x, y: x / y, 'sqrt': lambda x, y: mp.sqrt(x), 'sin': lambda x, y: mp.sin(x), 'cos': lambda x, y: mp.cos(x), 'S': lambda x, y: S(x), 'T': lambda x, y: T(x), 'N': lambda x, y: N(x), 'ang': lambda x, y: mp.atan2(x, y), **{k: (lambda g: lambda x, y: g(x))(g) for k, g in d1.items()}}
    iv = {'Isin': mp.sin, 'Icos': mp.cos, 'IT': T, 'IN': N}; rnd = 0
    for l in out:
        q = l.split()
        if not q: continue
        if q[0] == 'round': rnd = int(q[1]); continue
        o = q[0]; x, y, a, b = [mpf(float.fromhex(s)) for s in q[1:]]
        if o in ('third',): continue
        if o in ('H', 'PI', 'HP'): v = {'H': mp.pi / 8, 'PI': mp.pi, 'HP': mp.pi / 2}[o]; bad += not a < v < b; n += 1; continue
        if o in iv:
            for z in (x, y, (x + y) / 2, x + (y - x) * mpf('0.3')): v = iv[o](z); n += 1; bad += not a <= v <= b
            continue
        v = pf[o](x, y); n += 1
        if not a <= v <= b: bad += 1; print('BAD', bits, l, v)
        else: wid[o] = max(wid.get(o, 0), float((b - a) / max(1, abs(v))))
    return bits, n, bad, rnd, {k: '%.1e' % v for k, v in wid.items()}
if __name__ == '__main__':
    exact_part()
    with Pool(20) as P:
        a = P.map_async(lib, [(n, s) for n in F2 for s in range(3)], 1); b = P.map_async(prim, [0, 20, 30, 40], 1); L = a.get(); R = b.get()
    for n in F2:
        w = max(x[1] for x in L if x[0] == n); wu = max(x[2] for x in L if x[0] == n); chk(f'UCRT/CPython {n}: worst abs error {w:.2e} ({wu:.2f} ulp) vs pad 1e-14 (margin x{1e-14 / w:.0f})', w < 2.5e-15)
    for bits, n, bad, rnd, wid in R: chk(f'own primitives (grid 2^-{bits or "none"}): {n} enclosures, {bad} violations, hardware round-up active={rnd}, worst widths {wid}', bad == 0 and rnd == 1)
    print('ROUNDING AUDIT', 'PASS' if ok else 'FAIL'); sys.exit(0 if ok else 1)
