"""s1_run_originals.py : re-run, on THIS machine, the untouched author verifier (shell.cpp, ext.cpp) and
Channel H's myext.cpp from byte-identical copies in workspace/s1_run/{orig,ref} (MSVC builds), plus the exact python checks.
Exit 0 iff every run is complete and has 0 uncleared boxes."""
import hashlib, json, os, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
RUN = os.path.join(ROOT, 'workspace', 's1_run'); O = os.path.join(RUN, 'orig'); R = os.path.join(RUN, 'ref')
JOBS = int(os.environ.get('S1_JOBS', '24'))
sha = lambda p: hashlib.sha256(open(p, 'rb').read()).hexdigest()
for src, dst in ((os.path.join(ROOT, 'duet_verifier', 'proof'), O), (os.path.join(ROOT, 'duet_referee', 'ref'), R)):
    for f in os.listdir(src):
        if f.endswith(('.cpp', '.h', '.py', '.json')) and f != 'psd.py':
            assert sha(os.path.join(src, f)) == sha(os.path.join(dst, f)), f'copy differs from input: {f}'
print('copies are byte-identical to the read-only inputs')
def run(cmd, cwd):
    t = time.time(); p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True); return p.returncode, p.stdout.strip(), p.stderr.strip(), time.time() - t
res = {'python': {}, 'shell': {}, 'exterior': {}, 'myext': {}}; ok = True
# psd.py hard-codes /root paths: patch the paths only
s = open(os.path.join(ROOT, 'duet_referee', 'ref', 'psd.py'), encoding='utf8').read()
s = s.replace("/root/src_untrusted/proof/table.h", os.path.join(O, 'table.h').replace('\\', '/')).replace("/root/ref", R.replace('\\', '/'))
open(os.path.join(R, 'psd_local.py'), 'w', encoding='utf8').write(s)
for name, cwd, need in (('identities.py', O, 'PASS'), ('verify4.py', O, 'exact equalities hold'), ('ivtest.py', O, 'violations 0'),
                        ('psd_local.py', R, 'ALL PSD EXACT: True'), ('cluster.py', R, 'type -'), ('strict.py', R, 'identity')):
    exe = [sys.executable, name]
    if name == 'ivtest.py':   # './ivtest' needs a Windows path
        t = open(os.path.join(O, name)).read().replace("['./ivtest']", "[%r]" % os.path.join(O, 'ivtest.exe')); open(os.path.join(O, 'ivtest_local.py'), 'w').write(t); exe = [sys.executable, 'ivtest_local.py']
    env = dict(os.environ, PYTHONPATH=R); t0 = time.time()
    p = subprocess.run(exe, cwd=cwd, capture_output=True, text=True, env=env, shell=False)
    good = p.returncode == 0 and need in p.stdout; ok &= good
    res['python'][name] = {'exit': p.returncode, 'ok': good, 'seconds': round(time.time() - t0, 1), 'tail': p.stdout.strip().split('\n')[-6:], 'stderr': p.stderr[-400:]}
    print(name, 'OK' if good else 'FAIL', *res['python'][name]['tail'], p.stderr[-300:], sep='\n   ')
NP = 32
def par(tasks):
    with ThreadPoolExecutor(JOBS) as ex: return list(ex.map(lambda t: run(*t), tasks))
def add(line, d, boxes='boxes', okw='certified'):
    g = lambda k: int(re.search(k + r' (-?\d+)', line).group(1)); d['boxes'] = d.get('boxes', 0) + g(boxes); d['certified'] = d.get('certified', 0) + g(okw)
    d['uncleared'] = d.get('uncleared', 0) + g('UNCLEARED'); d['parts'] = d.get('parts', 0) + 1
t0 = time.time()
tasks = [([os.path.join(O, 'shell.exe'), str(r), str(p), str(NP)], O) for r in range(1, 15) for p in range(NP)]
for (cmd, _), (rc, out, err, dt) in zip(tasks, par(tasks)): add(out, res['shell'].setdefault(cmd[1], {}))
tasks = [([os.path.join(O, 'ext.exe'), str(p), str(NP)], O) for p in range(NP)]
for rc, out, err, dt in par(tasks): add(out, res['exterior'])
res['author_wall_seconds'] = round(time.time() - t0, 1)
al = list(res['shell'].values()) + [res['exterior']]
res['author_total'] = {k: sum(d[k] for d in al) for k in ('boxes', 'certified', 'uncleared')}
ok &= all(d['parts'] == NP and d['uncleared'] == 0 for d in al)
for r, d in res['shell'].items(): print('region', r, d)
print('exterior', res['exterior']); print('AUTHOR TOTAL', res['author_total'], res['author_wall_seconds'], 's')
for nm, a in (('full radii', '0.1 0.38 0.4 0.04'), ('halved radii', '0.05 0.19 0.2 0.02')):
    t0 = time.time(); d = res['myext'].setdefault(nm, {})
    for rc, out, err, dt in par([([os.path.join(R, 'myext.exe'), str(p), str(NP)] + a.split(), R) for p in range(NP)]): add(out, d, okw='proved')
    d['seconds'] = round(time.time() - t0, 1); ok &= d['parts'] == NP and d['uncleared'] == 0; print('myext', nm, d)
res['all_ok'] = bool(ok); json.dump(res, open(os.path.join(ROOT, 'workspace', 'step1_originals_rerun.json'), 'w'), indent=1)
print('ALL OK' if ok else 'FAILURE'); sys.exit(0 if ok else 1)
