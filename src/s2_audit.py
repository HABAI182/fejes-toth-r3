"""Audit of the FejesToth Lean library: tables vs the duet tables, forbidden tokens, warnings, axioms, statement hash.
Usage: python src/s2_audit.py  (after `lake build FejesToth *> workspace/step2_lake_build.log`)"""
import os; os.environ.setdefault("OPENBLAS_NUM_THREADS","1")
import re, sys, json, hashlib, subprocess, glob, pathlib
R=pathlib.Path(__file__).resolve().parent.parent; os.chdir(R)
sys.path.insert(0,str(R/'scripts')); sys.path.insert(0,str(R/'src'))
from audit_lean import strip_lean_comments, FORBIDDEN_PATTERNS, ALLOWED_AXIOMS
out={}
# 1. tables: Lean == duet_verifier/proof/table.h == src/ft4.py == cert4.json
K=(R/'FejesToth/Kernel.lean').read_text(encoding='utf8'); H=(R/'duet_verifier/proof/table.h').read_text()
def lean_rows(name):
    b=K[K.index(f'def {name} '):]; b=b[:b.index('| _, _')]
    return {(int(i),int(j)):[int(x) for x in v.split(',')] for i,j,v in re.findall(r'\| (\d), (\d) => \[([^\]]*)\]',b)}
def h_rows(name,n):
    v=[int(x) for x in re.findall(r'-?\d+',re.search(name+r'\[\d+\]\[9\]\s*=\s*\{(.*?)\};',H,re.S).group(1))]
    return {(i,j):v[9*(n*i+j):9*(n*i+j)+9] for i in range(n) for j in range(n)}
import ft4
cnt=0
for ln,hn,n,py in(('vRow','VT',5,ft4.Vt),('cRow','CT',2,ft4.Ct),('rRow','RT',2,ft4.Rt)):
    a,b=lean_rows(ln),h_rows(hn,n); assert len(a)==n*(n+1)//2
    p={(int(l.split()[0][0]),int(l.split()[0][1])):[int(x) for x in l.split()[1:]] for l in py.split('\n')}
    assert a==p
    for (i,j),v in b.items(): assert a[min(i,j),max(i,j)]==v; cnt+=1
out['tables']=f'21 Lean rows equal ft4.py and all {cnt} rows of table.h'
# 2. tokens
files=sorted(glob.glob('FejesToth/*.lean'))+['FejesToth.lean']; bad=[]
for f in files:
    c=strip_lean_comments(open(f,encoding='utf8').read())
    for pat in FORBIDDEN_PATTERNS+[r'maxHeartbeats',r'set_option',r'import Mathlib\s*$',r'debug\.']:
        for m in re.finditer(pat,c,re.M): bad.append((f,m.group(0)))
out['forbidden_tokens']=bad
root=open('FejesToth.lean',encoding='utf8').read()
out['modules_missing_from_root']=[f for f in files[:-1] if 'FejesToth.'+pathlib.Path(f).stem+'\n' not in root]
# 3. build log
log=pathlib.Path('workspace/step2_lake_build.log').read_text(encoding='utf-8',errors='replace').replace('\x00','')
out['build_ok']='Build completed successfully' in log
out['warnings']=[l for l in log.splitlines() if 'warning' in l.lower() and 'local changes' not in l]
# 4. axioms: every theorem and lemma of the library, through the built oleans
names=[]
for f in files[:-1]:
    ns='FejesToth'; c=strip_lean_comments(open(f,encoding='utf8').read())
    for l in c.splitlines():
        if m:=re.match(r'^namespace (\S+)',l): ns=ns if m[1]=='FejesToth' else ns+'.'+m[1]
        elif re.match(r'^end IsPSDKernel',l): ns='FejesToth'
        elif m:=re.match(r'^(?:@\[[^\]]*\] )?(?:theorem|lemma) (\S+)',l): names.append(ns+'.'+m[1])
chk=R/'workspace/s2_axioms_check.lean'
chk.write_text('import FejesToth\n'+''.join(f'#print axioms {n}\n' for n in names),encoding='utf8')
r=subprocess.run(['lake','env','lean',str(chk)],capture_output=True,text=True,encoding='utf8')
txt=re.sub(r'\n\s+',' ',r.stdout); rep={}
for m in re.finditer(r"'([^']+(?:'[^' ]*)?)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",txt):
    rep[m[1]]=set(x.strip() for x in (m[3] or '').split(',') if x.strip())
out['theorems_checked']=len(rep); out['theorems_listed']=len(names)
out['axioms_used']=sorted(set().union(*rep.values())) if rep else None
out['axioms_ok']=r.returncode==0 and len(rep)==len(set(names)) and all(a<=ALLOWED_AXIOMS for a in rep.values())
if not out['axioms_ok']: out['axiom_stderr']=(r.stdout+r.stderr)[-1500:]; out['unmatched']=sorted(set(names)-set(rep))[:10]
# 5. hash
h=hashlib.sha256((R/'FejesToth/Statement.lean').read_bytes()).hexdigest()
(R/'workspace/s2_statement_sha256.txt').write_text(h+'\n'); out['statement_sha256']=h
out['PASS']=not bad and not out['modules_missing_from_root'] and out['build_ok'] and not out['warnings'] and out['axioms_ok']
print(json.dumps(out,indent=1,ensure_ascii=False)); (R/'workspace/s2_audit.json').write_text(json.dumps(out,indent=1,ensure_ascii=False),encoding='utf8')
