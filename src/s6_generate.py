"""s6_generate.py : runs s6_cgen on all 16 charts -> workspace/s6_certs/*.json ; the replay statistics go to workspace/s6_run/gen.txt"""
import os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); EXE = os.path.join(ROOT, 'workspace', 's6_run', 'bin', 's6_cgen_count.exe'); OUT = os.path.join(ROOT, 'workspace', 's6_certs')
NAME = {**{r: f'reg{r:02d}' for r in range(1, 15)}, 15: 'ext_pos', 16: 'ext_neg'}; TH = {15: 11, 1: 6, 3: 5, 16: 4}
def go(r): return r, subprocess.run([EXE, str(r), '-j', str(TH.get(r, 2)), '-o', os.path.join(OUT, NAME[r]+'.json')]+sys.argv[1:], capture_output=True, text=True)
if __name__ == '__main__':
    os.makedirs(OUT, exist_ok=True); t = time.time(); bad = 0; S = []
    with ThreadPoolExecutor(5) as P:
        for r, p in P.map(go, [15, 1, 3, 16, 2, 13, 7, 4, 14, 12, 11, 10, 9, 8, 6, 5]): bad += p.returncode != 0; S.append(p.stdout.strip()+p.stderr.strip()); print(S[-1][:150], flush=True)
    open(os.path.join(ROOT, 'workspace', 's6_run', 'gen.txt'), 'w').write('\n'.join(S)); print('TOTAL LEAVES', sum(int(x.split('leaves')[1].split()[0]) for x in S if 'leaves' in x), 'Mmul', round(sum(float(x.split('Mmul')[1].split()[0]) for x in S if 'Mmul' in x), 3), 'failed charts', bad, f'{time.time()-t:.0f} s'); sys.exit(1 if bad else 0)
