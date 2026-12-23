"""s1_box_compression_analysis.py : how many boxes does a complete proof (14 charts + exterior) need?  All counts are measured by the rigorous verifier s1_verify.exe.
A) effect of the mean-value bound vs first-order intervals, B) effect of the shell radii (one-at-a-time sweep around the chosen optimum), C) effect of dyadic precision 2^-p and low Taylor degree,
D) arithmetic cost per tree node for a Lean checker.   Writes workspace/step1_box_compression.json ; exit 0 iff the headline configuration closes with < 100000 leaves."""
import json, os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); BIN = os.path.join(ROOT, 'workspace', 's1_run', 'bin'); CFG = json.load(open(os.path.join(ROOT, 'src', 's1_compressed_config.json')))
AUTHOR = {1: 95280, 2: 138708, 3: 96408, 4: 2739812, 5: 4096, 6: 4096, 7: 4126388, 8: 4100, 9: 11290, 10: 5400, 11: 4462, 12: 13510, 13: 269932, 14: 748546, 'ext': 652764}
USE = {1: 'w0 a0 q0 w1', 2: 'w0 a0 al w1', 3: 'a0 ac r0 s0 q0 w1', 4: 'a0 ac r0 s0 w1', 5: 'ac q0 s0', 6: 'ac s0', 7: 'ac r0 xf', 8: 'xf', 9: 'xf', 10: 'xf', 11: 'w0 a0 q0 w1', 12: 'w0 a0 q0 w1', 13: 'a0 ac r0 s0 q0 w1', 14: 'a0 ac r0 s0 q0 w1', 15: 'w0 a0 xf r0 al', 16: 'w0 a0 xf r0 al'}
MEMO = {}
def one(t):
    r, cfg, ex, exe = t; key = (r, tuple((k, cfg[k]) for k in USE[r].split()), ex, exe)
    if key not in MEMO:
        out = subprocess.run([os.path.join(BIN, exe), str(r), '-j', '6'] + [y for k, v in key[1] for y in ('-' + k, str(v))] + list(ex), capture_output=True, text=True).stdout
        m = re.search(r'nodes (\d+) proved (\d+) outside (\d+) UNCLEARED (\d+)', out); o = re.search(r'muldiv (\d+) elementary (\d+) onleaves (\d+)', out); MEMO[key] = tuple(map(int, m.groups())) + (tuple(map(int, o.groups())) if o else (0, 0, 0)) if m else None
    return MEMO[key]
def total(cfg, ex=(), exe='s1_verify.exe', regs=range(1, 17)):
    with ThreadPoolExecutor(4) as P: R = list(P.map(one, [(r, cfg, ex, exe) for r in regs]))
    if any(x is None for x in R): return {'valid': False}
    return {'valid': all(x[3] == 0 for x in R), 'nodes': sum(x[0] for x in R), 'leaves': sum(x[1] + x[2] for x in R), 'proved': sum(x[1] for x in R), 'muldiv': sum(x[4] for x in R), 'elementary': sum(x[5] for x in R), 'onleaves': sum(x[6] for x in R), 'per_region_leaves': [x[1] + x[2] for x in R], 'per_region_nodes': [x[0] for x in R], 'open_regions': [r for r, x in zip(regs, R) if x[3]]}
A, C = CFG['author'], CFG['compressed']; J = {}
J['author_code_nodes'] = AUTHOR; print('author code total nodes', sum(AUTHOR.values()))
a1 = total(A); J['author_radii_meanvalue'] = a1; print('own verifier, author radii: nodes', a1['nodes'], 'leaves', a1['leaves'])
cap = ('-first', '-max', '40000'); fo = {}
for r in range(1, 17):
    if r in (5, 6): continue
    x = one((r, A, cap, 's1_verify.exe')); fo[r] = {'nodes': x[0], 'closed_within_cap': x[3] == 0, 'meanvalue_nodes': one((r, A, (), 's1_verify.exe'))[0]}
J['first_order_only'] = fo; print('first-order intervals only (work cap 40000 nodes per subtree):', {r: (v['nodes'], 'closed' if v['closed_within_cap'] else 'NOT closed') for r, v in fo.items()})
best = total(C); J['compressed'] = best; J['compressed_config'] = C; print('COMPRESSED: nodes', best['nodes'], 'leaves', best['leaves'], 'per region leaves', dict(zip(range(1, 17), best['per_region_leaves'])))
sw = {}
for k, vs in dict(w0=(.5, .7), w1=(.32, .4), a0=(.2, .35), ac=(.12, .14), r0=(.04, .06), q0=(.11, .14), xf=(.4,), al=(1.1, 1.5), s0=(.12,)).items():
    for v in vs: t = total({**C, k: v}, ('-max', '60000')); sw[f'{k}={v}'] = {q: t.get(q) for q in ('valid', 'nodes', 'leaves', 'open_regions')}; print('   sweep', f'{k}={v}', sw[f'{k}={v}'])
J['radius_sweep'] = sw; pr = {}
for p in (40, 30, 26, 24, 23, 22, 21): t = total(C, ('-p', str(p), '-low', '-max', '60000') if p <= 24 else ('-p', str(p), '-max', '60000')); pr[p] = {q: t.get(q) for q in ('valid', 'nodes', 'leaves', 'open_regions')}; print('   grid 2^-%d%s' % (p, ' low degree' if p <= 24 else ''), pr[p])
J['precision_sweep'] = pr
c = total(C, ('-p', '24', '-low'), 's1_verify_count.exe'); J['cost_grid24_lowdegree'] = {'interval_mul_div_total': c['muldiv'], 'per_node': round(c['muldiv'] / c['nodes']), 'inside_elementary_functions': c['elementary'], 'spent_on_leaves': c['onleaves'], 'per_leaf': round(c['onleaves'] / c['leaves']), 'nodes': c['nodes'], 'leaves': c['leaves'], 'open_regions': c['open_regions']}; print('cost at 24 bits:', J['cost_grid24_lowdegree'])
ok = best['valid'] and best['leaves'] < 100000 and pr[24]['valid'] and pr[24]['leaves'] < 100000
json.dump(J, open(os.path.join(ROOT, 'workspace', 'step1_box_compression.json'), 'w'), indent=1); print('COMPRESSION ANALYSIS', 'PASS' if ok else 'FAIL'); sys.exit(0 if ok else 1)
