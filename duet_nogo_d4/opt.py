import numpy as np, sys
from scipy.optimize import minimize
d=int(sys.argv[1]);r=np.random.default_rng(d);T=(d-1)*np.pi/2/d;best={};import time;t0=time.time();cnt=0;ov=-9
def f(z,M,weighted):
    X=z[:M*d].reshape(M,d);n=np.linalg.norm(X,axis=1);U=X/n[:,None];q=z[M*d:] if weighted else np.zeros(M);w=np.exp(q-q.max());w/=w.sum()
    G=U@U.T;c=np.sqrt(G*G+1e-14);c=np.minimum(c,1);th=np.arccos(c);np.fill_diagonal(th,0);e=w@th@w
    s=np.sqrt(np.maximum(1-c*c,1e-14));dG=-G/c/s;np.fill_diagonal(dG,0);g=2*((w[:,None]*w)*dG)@U;g=(g-(g*U).sum(1)[:,None]*U)/n[:,None]
    gw=2*(th@w)*w;gw-=w*gw.sum();return -e,-np.r_[g.ravel(),gw] if weighted else -g.ravel()
while time.time()-t0<50:
    M=int(r.choice([d+1,d+2,2*d-1,2*d,2*d+1,3*d,3*d+1,4*d]));wt=r.random()<.6;z=r.normal(size=M*d+(M if wt else 0))
    if r.random()<.3: z[:M*d]+=3*np.eye(d)[r.integers(0,d,M)].ravel()
    s=minimize(f,z,args=(M,wt),jac=True,method='L-BFGS-B',options=dict(maxiter=1500));cnt+=1
    # exact recomputation
    X=s.x[:M*d].reshape(M,d);U=X/np.linalg.norm(X,axis=1)[:,None];q=s.x[M*d:] if wt else np.zeros(M);w=np.exp(q-q.max());w/=w.sum();c=np.minimum(abs(U@U.T),1);np.fill_diagonal(c,1);e=w@np.arccos(c)@w
    k=(M,wt);best[k]=max(best.get(k,-9),e-T)
print('d',d,'runs',cnt,'best (energy - target):',' '.join('%d%s:%.1e'%(k[0],'w' if k[1] else '',v) for k,v in sorted(best.items())))
