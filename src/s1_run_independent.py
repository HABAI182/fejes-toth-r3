"""s1_run_independent.py : runs the independent verifier (src/s1_native, built by build.bat) on all 14 charts + exterior (15: type +, 16: type -) for
 (1) the author's radii, (2) the compressed radii, in double precision with hardware round-up, and (3) compressed radii on a 2^-24 grid with degree<=9 Taylor polynomials.
Also negative controls: shifted claims that are false must NOT be certified.  Writes workspace/step1_independent_run.json ; exit 0 iff everything closes and all controls are rejected."""
import json, os, re, subprocess, sys
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); B = os.path.join(ROOT, 'workspace', 's1_run', 'bin', 's1_verify.exe'); CFG = json.load(open(os.path.join(ROOT, 'src', 's1_compressed_config.json')))
def run(r, cfg, *extra):
    a = [y for k, v in cfg.items() for y in ('-' + k, str(v))]; out = subprocess.run([B, str(r)] + a + list(extra), capture_output=True, text=True).stdout.strip()
    m = re.search(r'nodes (\d+) proved (\d+) outside (\d+) UNCLEARED (\d+) worst (\S+) maxdepth (\d+) minedge 2\^(\S+)', out)
    return dict(zip(('nodes', 'proved', 'outside', 'uncleared', 'worst', 'maxdepth', 'log2_min_edge'), [int(m[i]) for i in range(1, 5)] + [float(m[5]), int(m[6]), float(m[7])]))
if __name__ == '__main__':
    R = {}; ok = True
    for name, cfg, ex in (('author_radii_double', 'author', ()), ('compressed_double', 'compressed', ()), ('compressed_grid24_lowdegree', 'compressed', ('-p', '24', '-low'))):
        d = {r: run(r, CFG[cfg], *ex) for r in range(1, 17)}; t = {k: sum(x[k] for x in d.values()) for k in ('nodes', 'proved', 'outside', 'uncleared')}; t['leaves'] = t['proved'] + t['outside']; t['shell_nodes'] = sum(d[r]['nodes'] for r in range(1, 15))
        assert all(x['nodes'] == 2 * (x['proved'] + x['outside']) - 1 for x in d.values()), 'tree is incomplete'
        ok &= t['uncleared'] == 0; R[name] = {'regions': d, 'total': t}; print(name, t); print('   ', {r: (x['proved'], x['outside']) for r, x in d.items()})
    ctl = {}
    for r, sh in ((1, .15), (2, .05), (3, .06), (4, .05), (7, .05), (8, 120), (9, 16), (10, 16), (11, .15), (12, .06), (13, .05), (14, .05), (15, .01), (16, .01)):
        x = run(r, CFG['author'], '-shift', str(sh), '-max', '3000'); ctl[r] = x['uncleared']; ok &= x['uncleared'] > 0
    print('negative controls (false claim quotient > shift): uncleared boxes', ctl); R['negative_controls_uncleared'] = ctl; R['all_ok'] = bool(ok)
    json.dump(R, open(os.path.join(ROOT, 'workspace', 'step1_independent_run.json'), 'w'), indent=1); print('INDEPENDENT RUN', 'PASS' if ok else 'FAIL'); sys.exit(0 if ok else 1)
