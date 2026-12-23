"""s3_bitexact_audit.py : on every leaf of every certificate the bound of the C++ generator and of the python mirror must be the same integer; also collects operation counts.
-> workspace/s3_run/opcounts.json ; exit 0 iff all equal"""
import json, os, subprocess, sys
from multiprocessing import Pool
import s3_int_mirror_verify as M
ROOT = M.ROOT; BIN = os.path.join(ROOT, 'workspace', 's3_run', 'bin'); TMP = os.path.join(ROOT, 'workspace', 's3_run', 'tmp'); CERT = os.path.join(ROOT, 'workspace', 's3_certs')
def cpp(r):
    d = os.path.join(TMP, f'dump{r}.txt'); p = subprocess.run([os.path.join(BIN, 's3_gen_count.exe'), str(r), '-verify', os.path.join(CERT, M.FILES[r]), '-dump', d], capture_output=True, text=True); return r, p.returncode, p.stdout, [int(x) for x in open(d)]
def py(a):
    r, L = a; F = M.CHART[r][0]
    if r in (5, 6): return [F()]
    return [int(not M.check_out(F, b)) if c == 3 else M.bound_iv(F, b) if c == 4 else M.bound_mv(F, b, (c-5) & 1023, (c-5) >> 10) for _, b, c in L]
if __name__ == '__main__':
    os.makedirs(TMP, exist_ok=True); M.load_tables(); bad = 0; ops = {}
    with Pool(int(os.environ.get("S3J", "28")), M.load_tables) as P:
        C = P.map(cpp, range(1, 17), 1); todo = []
        for r in range(1, 17): L = list(M.walk(M.load(r), M.CHART[r][1], M.CHART[r][2])); todo += [(r, L[i:i+40]) for i in range(0, len(L), 40)]
        V = {r: [] for r in range(1, 17)}
        for (r, _), v in zip(todo, P.imap(py, todo, 4)): V[r] += v
    for r, rc, out, d in C:
        diff = sum(a != b for a, b in zip(d, V[r]))+abs(len(d)-len(V[r])); bad += diff+(rc != 0); w = [x for x in V[r] if x > 0]; ops[r] = dict(zip(('im', 'id', 'table', 'interval', 'addsub'), zip(*[iter(map(int, out.split('counts')[1].split()))]*5))) if 0 else [int(x) for x in out.split('counts')[1].split()]
        print(f'chart {r:2d}: {len(d)} leaves, different bounds {diff}, smallest positive bound {min(w)} (= {min(w)/2**28:.4g} on the scale 6000)')
    json.dump({'order': 'for kind in (outside, interval, mean-value): integer mult, integer div, table look-ups, interval mult/div, add/sub', 'counts': ops}, open(os.path.join(ROOT, 'workspace', 's3_run', 'opcounts.json'), 'w'))
    T = [sum(ops[r][k] for r in ops) for k in range(15)]; n = sum(len(x[3]) for x in C); print('totals per kind', T); s = [sum(T[k::5]) for k in range(5)]
    print(f'per leaf (mean over {n}): integer mult {s[0]/n:.1f} div {s[1]/n:.1f} table look-ups {s[2]/n:.1f} interval mult/div {s[3]/n:.1f} add/sub {s[4]/n:.1f}')
    print('BIT-EXACT AUDIT', 'PASS' if not bad else 'FAIL'); sys.exit(1 if bad else 0)
