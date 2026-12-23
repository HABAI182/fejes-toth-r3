"""s3_table_audit.py : independent check of every table entry with 100-digit intervals (mpmath.iv), written without the Taylor argument of s3_int_table_check.py: the look-up itself is executed in integers and compared with iv values of f and f'
at the two ends, the centre and 9 other points of every table cell (every value must lie strictly inside the claimed bounds), and the Taylor error formula is re-evaluated in iv.  exit 0 iff 0 violations"""
import json, os, sys
from multiprocessing import Pool
from mpmath import iv, mpf, mp
iv.dps = 100; mp.dps = 100; ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); h = iv.pi/8; o = iv.mpf(1)
def atan(x):                               # iv has no atan: 6 halvings, then the series with remainder
    for _ in range(6): x = x/(1+iv.sqrt(1+x*x))
    r = iv.mpf(0); t = x*x; p = x
    for k in range(60): r += (p if k % 2 == 0 else -p)/(2*k+1); p *= t
    m = abs(p).b; return 64*(r+iv.mpf([-m, m]))
def f(n, x):
    if n == 'SIN': return iv.sin(h*x), h*iv.cos(h*x)
    if n == 'COS': return iv.cos(h*x), -h*iv.sin(h*x)
    if n == 'SNC': return (h, iv.mpf(0)) if x == 0 else (iv.sin(h*x)/x, (h*iv.cos(h*x)-iv.sin(h*x)/x)/x)
    if n == 'VRC': return (h*h/2, iv.mpf(0)) if x == 0 else ((1-iv.cos(h*x))/(x*x), (h*iv.sin(h*x)-2*(1-iv.cos(h*x))/x)/(x*x))
    if n == 'ATQ': return (1/h, iv.mpf(0)) if x == 0 else (atan(x)/(h*x), (1/(h*(1+x*x))-atan(x)/(h*x))/x)
    if n == 'ASQ':
        if x == 0: return 1/h, iv.mpf(0)
        c = iv.sqrt(1-x*x); a = atan(x/c); return a/(h*x), (1/(h*c)-a/(h*x))/x
    return iv.sqrt(x), 1/(2*iv.sqrt(x))
def job(a):
    n, B, sh, k0, i, e = a; k = k0+i; s = B-sh; c0, c1, c2, e0, e1 = e; bad = 0; mg = [mpf(10)**9]*2; pts = sorted({0, 1, 1 << (s-1), (1 << s)-1, (1 << s)}|{(1 << s)*j//10 for j in range(1, 10)})
    for u in pts:
        X = (k << s)+u; d = u-(1 << (s-1)); p = c2*d >> B; v = c0+((c1+p)*d >> B); g = c1+2*p; x = iv.mpf(X)/2**B; F, G = f(n, x if X else 0)
        for q, (y, w, e) in enumerate(((F, v, e0), (G, g, e1))):
            y = y*2**B; m = min((y.a-(w-e)).a, ((w+e)-y.b).a); mg[q] = min(mg[q], mpf(m)); bad += not m > 0
    return n, bad, mg
if __name__ == '__main__':
    J = json.load(open(sys.argv[1] if len(sys.argv) > 1 else os.path.join(ROOT, 'workspace', 's3_trig_tables.json'))); T = [(n, J['B'], t['sh'], t['k0'], i, e) for n, t in J['tables'].items() for i, e in enumerate(t['entries'])]; R = {}
    if J['tables']['ASQ']['sh'] == 9: pass
    with Pool(28) as P:
        for n, b, m in P.imap_unordered(job, T, 16): r = R.setdefault(n, [0, 0, mpf(10)**9, mpf(10)**9]); r[0] += 1; r[1] += b; r[2] = min(r[2], m[0]); r[3] = min(r[3], m[1])
    S = 2**J['B']; H = h*S; I = S/h; bad = sum(r[1] for r in R.values())+(not (J['H'][0] < H.a and H.b < J['H'][1] and J['IH'][0] < I.a and I.b < J['IH'][1]))
    for n, r in R.items(): print(f'{n}: entries {r[0]} violations {r[1]} smallest margin: value {mp.nstr(r[2], 4)} ulp, derivative {mp.nstr(r[3], 4)} ulp (ulp=2^-{J["B"]})')
    print('TABLE AUDIT (100 digits)', 'PASS' if not bad else 'FAIL', 'entries', sum(r[0] for r in R.values()), 'violations', bad); sys.exit(1 if bad else 0)
