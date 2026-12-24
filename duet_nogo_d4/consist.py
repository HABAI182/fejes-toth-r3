# (1) formulas of cert.py vs an explicit PSD kernel (m2.Model) that satisfies the forced identities: same F at each certificate triple?
import m2, cert, numpy as np
from m2 import Model, geom, rowsum
r=np.random.default_rng(0)
for d in (4,5,7):
    M=Model(d,2,6);u=np.zeros(M.nv-1)
    # random feasible variables: small psd blocks
    for c0,k,G,cnt in ((M.off[0],M.ke,M.Ge,len(M.ev)),(M.off[1],M.ko,M.Go,len(M.od))):
        w=np.linalg.cholesky(G);iu,wt=M.tri[k]
        for m in range(cnt): X=w@(lambda q:q@q.T/40)(r.normal(size=(k,k)))@w.T;u[c0+m*len(wt):c0+(m+1)*len(wt)]=X[iu]*wt
    R=np.radians([5,5.2]);T,val=cert.triples(R);C,tau,G0,Gp=cert.data(d,R)
    f0=lambda a:-a+tau(a)/2
    def Gam(i,j,c): k0,X=M.K(np.array([R[i]]),np.array([R[j]]),np.array([np.arccos(np.clip(c,-1,1))]));return (k0+X@u)[0]-C-f0(R[i])-f0(R[j])
    e=0
    for t,sg in T:
        th=[val[l] for l in t];p=[0. if l[0]=='n' else np.cos(val[l]) for l in t]
        F,L=cert.rowof(d,R,t,sg,val);F1=F-sum(co*Gam(i,j,c) for i,j,c,co in L)
        g=[(sg*p[o]-p[i]*p[j])/np.sin(th[i])/np.sin(th[j]) for o,i,j in((0,1,2),(1,0,2),(2,0,1))]
        A,b=rowsum(M,tuple(np.array([x]) for x in th)+tuple(np.array([np.arccos(x)]) for x in g));e=max(e,abs(F1-(b-A@u)[0]))
    print('d',d,'triples',len(T),'max |F(cert.py)-F(kernel)| = %.1e'%e,'| Gamma(0),Gamma(pi) vs forced %.1e'%max(max(abs(Gam(i,j,1.)-G0[i][j]),abs(Gam(i,j,-1.)-Gp[i][j])) for i in(0,1) for j in (0,1)))
