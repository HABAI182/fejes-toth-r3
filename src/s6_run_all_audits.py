"""s6_run_all_audits.py : runs the UNMODIFIED s3_* audit scripts on a certificate directory, several at a time under one core budget.
The s3 scripts find their inputs relative to __file__ and some of them write into workspace/s3_run, so they are executed from a staged copy
workspace/s6_run/stage_<tag>/{src,workspace,duet_verifier}; every staged file is compared by sha256 with its original.  Nothing outside workspace/s6_* is written.
usage: s6_run_all_audits.py [--certs DIR] [--tag TAG] [--bin DIR] [--cores N] [names...]     exit 0 iff every script exits 0 -> workspace/s6_run/audits_<tag>.json, *.log"""
import argparse, glob, hashlib, json, os, shutil, subprocess, sys, threading, time
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); J = os.path.join; W = J(ROOT, 'workspace')
sha = lambda f: hashlib.sha256(open(f, 'rb').read()).hexdigest()
# name: (cores used, arguments)
JOBS = {'s3_int_mirror_verify': 14, 's3_negative_controls': 14, 's3_bitexact_audit': 14, 's3_leaf_audit': 14, 's3_containment_audit': 14, 's3_coverage_audit': 16, 's3_int_table_check': 7, 's3_table_audit': 28}
def stage(certs, binp, tag):
    S = J(W, 's6_run', 'stage_'+tag)
    if os.path.isdir(S): shutil.rmtree(S)              # our own scratch copy
    src = [(f, J(S, 'src', os.path.basename(f))) for f in glob.glob(J(ROOT, 'src', 's3_*.py'))]
    src += [(f, J(S, 'workspace', 's3_certs', os.path.basename(f))) for f in glob.glob(J(certs, '*.json'))]
    src += [(f, J(S, 'workspace', 's3_run', 'bin', os.path.basename(f))) for f in glob.glob(J(binp, 's3_gen_c*.exe'))]
    src += [(J(W, 's3_trig_tables.json'), J(S, 'workspace', 's3_trig_tables.json')), (J(ROOT, 'duet_verifier', 'proof', 'table.h'), J(S, 'duet_verifier', 'proof', 'table.h'))]
    H = {}
    for a, b in src:
        os.makedirs(os.path.dirname(b), exist_ok=True); shutil.copyfile(a, b); H[os.path.relpath(a, ROOT)] = sha(a); assert sha(b) == H[os.path.relpath(a, ROOT)]
    assert len(glob.glob(J(S, 'workspace', 's3_certs', '*.json'))) == 16; return S, H
def main():
    p = argparse.ArgumentParser(); p.add_argument('--certs', default=J(W, 's3_certs')); p.add_argument('--bin', default=J(W, 's3_run', 'bin')); p.add_argument('--tag', default='s3'); p.add_argument('--cores', type=int, default=28); p.add_argument('names', nargs='*'); a = p.parse_args()
    S, H = stage(os.path.abspath(a.certs), os.path.abspath(a.bin), a.tag); names = a.names or list(JOBS); R = {}; cv = threading.Condition(); free = [a.cores]; t00 = time.time()
    def run(n):
        c = min(JOBS[n], a.cores)
        with cv:
            cv.wait_for(lambda: free[0] >= c); free[0] -= c
        t = time.time(); q = subprocess.run([sys.executable, '-B', J(S, 'src', n+'.py')]+(['-j', str(c)] if n == 's3_int_mirror_verify' else []), cwd=S, env={**os.environ, 'S3J': str(c), 'OPENBLAS_NUM_THREADS': '1'}, stdin=subprocess.DEVNULL, capture_output=True, text=True); dt = time.time()-t
        with cv: free[0] += c; cv.notify_all()
        open(J(W, 's6_run', f'{a.tag}_{n}.log'), 'w', encoding='utf8').write(q.stdout+('\n--- stderr\n'+q.stderr if q.stderr else '')+f'\nexit {q.returncode}\n')
        R[n] = dict(exit=q.returncode, seconds=round(dt, 1), cores=c, last=(q.stdout.strip().split('\n') or [''])[-1]); print(f'{n}: exit {q.returncode}, {dt:.1f} s on {c} cores | {R[n]["last"]}', flush=True)
        if q.returncode: print(q.stderr[-2000:], flush=True)
    T = [threading.Thread(target=run, args=(n,)) for n in names]; [t.start() for t in T]; [t.join() for t in T]
    same = all(sha(J(ROOT, f)) == h for f, h in H.items()); bad = [n for n in names if R[n]['exit']]
    json.dump(dict(certs=os.path.relpath(a.certs, ROOT), results={n: R[n] for n in names}, originals_unchanged_during_run=same, sha256=H, wall_seconds=round(time.time()-t00, 1)), open(J(W, 's6_run', f'audits_{a.tag}.json'), 'w'), indent=1)
    print('ALL AUDITS', 'PASS' if not bad and same else f'FAIL {bad} originals unchanged {same}', f'wall {time.time()-t00:.0f} s'); return 1 if bad or not same else 0
if __name__ == '__main__': sys.exit(main())
