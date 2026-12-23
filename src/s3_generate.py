"""s3_generate.py : runs the C++ generator on all 16 charts in parallel -> workspace/s3_certs/*.json"""
import os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); EXE = os.path.join(ROOT, 'workspace', 's3_run', 'bin', 's3_gen_certs.exe'); OUT = os.path.join(ROOT, 'workspace', 's3_certs')
NAME = {**{r: f'reg{r:02d}' for r in range(1, 15)}, 15: 'ext_pos', 16: 'ext_neg'}
TH = {15: 11, 1: 7, 3: 6, 2: 4, 16: 2}          # threads; the long charts run together, 30 threads in total
def go(r): return r, subprocess.run([EXE, str(r), '-j', str(TH.get(r, 2)), '-o', os.path.join(OUT, NAME[r]+'.json')]+sys.argv[1:], capture_output=True, text=True)
if __name__ == '__main__':
    os.makedirs(OUT, exist_ok=True); t = time.time(); bad = 0; tot = 0
    with ThreadPoolExecutor(5) as P:
        for r, p in P.map(go, [15, 1, 3, 2, 16, 13, 7, 4, 14, 12, 11, 10, 9, 8, 6, 5]):
            print(p.stdout.strip(), p.stderr.strip()); bad += p.returncode != 0; tot += int(p.stdout.split('leaves')[1].split()[0]) if p.returncode == 0 else 0
    print('TOTAL LEAVES', tot, 'failed charts', bad, f'{time.time()-t:.0f} s'); sys.exit(1 if bad else 0)
