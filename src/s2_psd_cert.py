"""Exact sum-of-squares certificates for the three block-circulant matrices V, C+R, C-R over Z/16.
Find integers g_{r,i}(s), d_r > 0, N > 0 with  N*T_ij(k) = sum_r d_r sum_{s mod 16} g_{r,i}(s+k) g_{r,j}(s)."""
import os; os.environ.setdefault("OPENBLAS_NUM_THREADS","4")
import json, sys
from fractions import Fraction as Fr
from math import lcm, gcd
import numpy as np
from scipy.optimize import linprog
sys.path.insert(0,'src')
from ft4 import Vt, Ct, Rt
def tab(t,n):
    T=[[None]*n for _ in range(n)]
    for l in t.split("\n"):
        p=l.split(); a,b=int(p[0][0]),int(p[0][1]); v=[int(x) for x in p[1:]]; T[a][b]=v; T[b][a]=v
    return np.array(T,dtype=object)
V,C,R=tab(Vt,5),tab(Ct,2),tab(Rt,2)
ks=[min(k,16-k) for k in range(16)]
def fourier(T): return np.array([[[sum(float(T[i,j,ks[k]])*np.cos(m*k*np.pi/8) for k in range(16)) for m in range(9)] for j in range(T.shape[1])] for i in range(T.shape[0])])
def autoc(g):
    n=len(g); return np.array([[[sum(int(g[i][(s+k)%16])*int(g[j][s]) for s in range(16)) for k in range(9)] for j in range(n)] for i in range(n)],dtype=object)
def synth(h):  # h[m], m=0..8 -> even function values at 0..8
    return np.array([sum(h[m if m<=8 else 16-m]*np.cos(2*np.pi*m*s/16) for m in range(16))/16 for s in range(9)])
def cand_free(T,rng,scale):
    F=fourier(T); H=[]
    for m in range(9):
        w,U=np.linalg.eigh(F[:,:,m]); H.append(U@(np.sqrt(np.maximum(w,0))*((lambda u:u/np.linalg.norm(u))(rng.normal(size=len(w))))))
    H=np.array(H)
    G=np.array([synth(H[:,i]) for i in range(T.shape[0])]); return G/np.abs(G).max()*scale
def ext(v): return [v[ks[s]] for s in range(16)]
def fixV(G):
    g1=[int(round(x)) for x in G[1]]; g=[int(round(x)) for x in G[2]]
    c=2*g[2]+2*g[6]; 
    g[7]=c-g[1]-g[3]-g[5]; g[8]=c-2*g[4]-g[0]
    g1,g2=ext(g1),ext(g); g4=[-(g2[(k+4)%16]+g2[(k+12)%16]) for k in range(16)]
    g3=[0]*16
    for k in range(16): g3[(k+8)%16]=-g1[k]-g4[(k+4)%16]
    return [[c]*16,g1,g2,g3,g4]
def solve(name,T,n,scale,fix=None,seed=0):
    rng=np.random.default_rng(seed); cs=[]
    while len(cs)<n:
        G=cand_free(T,rng,scale); g=fix(G) if fix else [ext([int(round(x)) for x in r]) for r in G]
        cs.append(g)
    A=[autoc(g) for g in cs]; idx=[(i,j,k) for i in range(T.shape[0]) for j in range(i,T.shape[0]) for k in range(9)]
    M=[[a[i,j,k] for a in A] for (i,j,k) in idx]; b=[T[i,j,k] for (i,j,k) in idx]
    Mf=np.array(M,float); bf=np.array(b,float)
    w=rng.uniform(1,2,size=n)*Mf[0]
    r=linprog(w,A_eq=Mf,b_eq=bf,bounds=(0,None),method='highs-ds')
    print(name,r.status,r.message, flush=True)
    if r.status: return None
    S=[i for i in range(n) if r.x[i]>1e-9]; print(' support',len(S),'min',min(r.x[S]))
    # exact solve
    rows=[[Fr(int(M[e][s])) for s in S]+[Fr(int(b[e]))] for e in range(len(idx))]; r0=0
    for col in range(len(S)):
        p=next(i for i in range(r0,len(rows)) if rows[i][col]!=0); rows[r0],rows[p]=rows[p],rows[r0]
        pv=rows[r0][col]; rows[r0]=[x/pv for x in rows[r0]]
        for i in range(len(rows)):
            if i!=r0 and rows[i][col]!=0:
                f=rows[i][col]; rows[i]=[x-f*y for x,y in zip(rows[i],rows[r0])]
        r0+=1
    assert all(x==0 for q in rows[r0:] for x in q),'inconsistent'
    d=[rows[i][-1] for i in range(len(S))]; assert all(x>0 for x in d),'neg'
    N=1
    for x in d:N=lcm(N,x.denominator)
    D=[int(x*N) for x in d]; print(' N digits',len(str(N)))
    gs=[cs[s] for s in S]
    for i in range(T.shape[0]):
        for j in range(T.shape[0]):
            for k in range(16):
                assert N*int(T[i,j,ks[k]])==sum(dr*sum(g[i][(s+k)%16]*g[j][s] for s in range(16)) for dr,g in zip(D,gs))
    print(' exact OK'); return dict(N=str(N),d=[str(x) for x in D],g=gs)
if __name__=="__main__":
    out={}
    for name,T,fix,scales in (('V',V,fixV,(5,8,12,20,40)),('P',C+R,None,(3,4,6,9,15,30)),('M',C-R,None,(3,4,6,9,15,30))):
        for sc in scales:
            print(name,'scale',sc)
            try: q=solve(name,T,900,sc,fix)
            except AssertionError as e: print('  fail',e); q=None
            if q: out[name]=q; break
    json.dump(out,open('workspace/s2_psd_cert.json','w')); print({k:len(v['d']) for k,v in out.items()})
