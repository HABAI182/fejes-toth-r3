"""s6_compress_study.py : can other chart constants make the certificates smaller?  batched coordinate search over the dyadic chart constants (greedy trees, no reductions).  objective: total integer mult + 2 div over all leaves, in millions.
ALO, AMX, TAU are derived (tightest multiple of 1/64 allowed by check_constants).  A candidate must satisfy check_constants() and both one-box cluster charts.   usage: s6_compress_study.py s6_cgen_count.exe seconds [K=V ...]"""
import os, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
import s3_int_mirror_verify as M
O = 1 << 28; EXE = os.path.join(M.ROOT, 'workspace', 's6_run', 'bin', sys.argv[1]); LIMIT = float(sys.argv[2]); RS = [15, 1, 2, 3, 16, 13, 7, 4, 14, 12, 11, 10, 9, 8]
USE = {'A0': [1, 2, 3, 4, 11, 12, 13, 14, 15, 16], 'AC': [3, 4, 13, 14], 'A7': [3, 4, 7, 13, 14], 'W0': [1, 2, 11, 12, 15, 16], 'W1': [1, 2, 3, 4, 11, 12, 13, 14], 'R0': [3, 4, 7, 13, 14, 15, 16], 'S0': [3, 4, 13, 14], 'Q0': [1, 3, 12, 13, 14], 'XF': [7, 8, 9, 10, 15, 16], 'AL': [2, 16], 'BLO': [3, 13, 14], 'ALO': [7], 'AMX': [11], 'TAU': [9]}
M.load_tables(); BASE = {k: v/O for k, v in M.CONST.items()}; memo = {}; P = ThreadPoolExecutor(28)
def derive(c):                             # -> completed constants or None
    G = M.__dict__; old = dict(M.CONST); c = dict(c)
    try:
        for k, v in c.items(): G[k] = int(v*O)
        def ok(w): return all(v for k, v in M.check_constants().items() if k.startswith(w))
        G['ALO'] = 0; k = int(64*c['A7'])
        while k > 0:
            G['ALO'] = k*O//64
            if ok('ALO'): break
            k -= 1
        c['ALO'] = k/64
        for n, hi in (('AMX', 192), ('TAU', 64)):
            for k in range(8, hi+1):
                G[n] = k*O//64
                if ok(n): c[n] = k/64; break
            else: return None
        if all(M.check_constants().values()) and G['A0'] <= M.ONE and G['A7'] <= G['AC'] <= G['A0'] <= G['AL'] and G['W1'] <= G['W0'] and G['R0'] <= G['Q0'] and M.clP() > 0 and M.clM() > 0 and c['ALO'] > 0: return c
    except M.Bad: pass
    finally: G.update(old)
def one(r, key, c):
    t = subprocess.run([EXE, str(r), '-j', '1', '-la', '0']+[y for k, v in c.items() for y in ('-'+k.lower(), repr(v))], capture_output=True, text=True).stdout
    m = re.search(r'leaves (\d+)', t)
    if not m or 'kind2' not in t: return 10**6, 1e6
    k = [int(x) for x in re.search(r'outside (\d+) interval (\d+) centred (\d+)', t).groups()]; q = [[float(y) for y in p.split()[1:]] for p in t.split('| kind')[1:]]; return int(m[1]), sum(a*(b[0]+2*b[1]) for a, b in zip(k, q))/1e6
def totals(L):                             # evaluate many configurations at once
    K = [{r: (r, tuple(c[k] for k in USE if r in USE[k])) for r in RS} for c in L]; job = {}
    for c, k in zip(L, K):
        for r in RS:
            if k[r] not in memo and k[r] not in job: job[k[r]] = P.submit(one, r, k[r], c)
    for k, f in job.items(): memo[k] = f.result()
    return [(sum(memo[k[r]][1] for r in RS), sum(memo[k[r]][0] for r in RS)+2, {r: memo[k[r]][0] for r in RS}) for k in K]
if __name__ == '__main__':
    t0 = time.time(); c = dict(BASE)
    for a in sys.argv[3:]: k, v = a.split('='); c[k] = float(v)
    c = derive(c); best = totals([c])[0]; print('start', c, best, f'{time.time()-t0:.0f} s', flush=True)
    st = {'A0': 1/16, 'AC': 1/16, 'A7': 1/16, 'W0': 1/4, 'W1': 1/16, 'XF': 1/8, 'AL': 1/4, 'R0': 1/32, 'S0': 1/64, 'Q0': 1/16, 'BLO': 1/8}
    while time.time()-t0 < LIMIT:
        mv = []
        for k in st:
            for d in (2, 1, -1, -2):
                n = derive(c | {k: c[k]+d*st[k]}) if c[k]+d*st[k] > 0 else None
                if n: mv.append((k, d, n))
        T = sorted(((t, k, d) for t, (k, d, n) in zip(totals([m[2] for m in mv]), mv)), key=lambda x: x[0][0]); T = [x for x in T if x[0][0] < best[0]*.999]
        if not T: break
        seen = set(); base = c
        for t, k, d in T:                  # accept the improving moves one after the other
            if k in seen or time.time()-t0 > LIMIT+15: continue
            n = derive(c | {k: base[k]+d*st[k]})
            if not n: continue
            b = totals([n])[0]
            if b[0] < best[0]*.9995: c, best = n, b; seen.add(k); print(f'{k} -> {n[k]}  cost {b[0]:.2f} leaves {b[1]}  {time.time()-t0:.0f} s', flush=True)
        if not seen: break
    print('final', c, best, f'{time.time()-t0:.0f} s')
