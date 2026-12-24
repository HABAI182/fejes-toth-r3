# verify4.py kernel4_xx.npz : independent check of a four-point witness, from vectors in R^4 only (numpy only, does not import the solver)
import numpy as np, sys, itertools
Z=np.load(sys.argv[1]); A=Z['A']; M=int(Z['M']); n=len(A); c=np.cos(np.radians(A)); c[A==90]=0; rng=np.random.default_rng(5)
TAB={t:({int(k):i for i,k in enumerate(Z['K%d'%t])},Z['S%d'%t]) for t in range(n) if 'K%d'%t in Z.files}
def side(v):
    i=int(np.argmin(np.abs(np.abs(v)-c))); assert abs(abs(v)-c[i])<1e-9,v; return i
def K(x,w,y,z,parts=None):
    """K_{x,w}(y,z) for unit vectors; lines, so signs are irrelevant"""
    g=x@w; w=w if g>=0 else -w; t=side(g); idx,S=TAB[t]
    def dec(y):
        a,b=x@y,w@y
        if abs(a)<1e-9:a=0.
        if abs(b)<1e-9:b=0.
        s=np.sign(a) if a else (np.sign(b) if b else 1.); y=s*y; a*=s;b*=s; key=(side(a)*n+side(b))*2+(b<0)
        r=y-(a*x if t==0 else 0)
        if t:
            e2=w-(x@w)*x; e2/=np.linalg.norm(e2); r=y-(x@y)*x-(e2@y)*e2
        return idx[key],r
    i,r=dec(y); j,q=dec(z); nr,nq=np.linalg.norm(r),np.linalg.norm(q)
    if nr<1e-6 or nq<1e-6: return S[0][i,j]
    D=np.clip(r@q/nr/nq,-1,1)
    if abs(D)<1e-9:D=0.
    if abs(abs(D)-1)<1e-9:D=np.sign(D)
    if t==0:
        p=[1.,D]
        for m in range(1,M): p.append(((2*m+1)*D*p[m]-m*p[m-1])/(m+1))
        f=np.array(p[:M+1]+[abs(D)==1,D if abs(D)==1 else 0])
    else:
        a=np.arccos(D); f=np.array([np.cos(m*a) for m in range(M+1)]+[round(np.cos(r_*a)) if D in(0,1,-1) else 0 for r_ in range(3)])
    return f@S[:,i,j]
PR=list(itertools.combinations(range(4),2)); q=Z['q']; eq=Z['eq']; Cd=3*np.pi/8
mn=9;me=0;inv=0
for k,(r,e) in enumerate(zip(q,eq)):
    G=np.eye(4)
    for (a,b),v in zip(PR,r): G[a,b]=G[b,a]=np.sign(v)*c[abs(v)-1]
    w,U=np.linalg.eigh(G); V=U*np.sqrt(np.maximum(w,0)); O=np.linalg.qr(rng.normal(size=(4,4)))[0]; P=rng.permutation(4); V=((V@O)*rng.choice([-1,1],4)[:,None])[P]; V/=np.linalg.norm(V,axis=1)[:,None]
    F=6*Cd-sum(np.radians(A[side(V[a]@V[b])]) for a,b in PR)-sum(K(V[a],V[b],*[V[j] for j in range(4) if j not in(a,b)]) for a,b in PR)
    if e: me=max(me,abs(F))
    else: mn=min(mn,F)
print('quadruples %d: max |slack| on %d equality quadruples %.1e ; min slack on the rest %.6f'%(len(q),eq.sum(),me,mn))
# PSD on actual point clouds + symmetry
low=[];sym=0
for t in TAB:
    x=np.eye(4)[0]; th=np.radians(A[t]); w=np.cos(th)*x+np.sin(th)*np.eye(4)[1] if t else x
    ks=Z['K%d'%t]; pts=[]
    for _ in range(90):
        k=int(rng.choice(ks)); gw=c[k//2%n]*(-1 if k%2 else 1); gx=c[k//2//n]; p2=0 if t==0 else (gw-np.cos(th)*gx)/np.sin(th); rho=np.sqrt(max(0,1-gx*gx-p2*p2)); u=rng.normal(size=3 if t==0 else 2)
        if rng.random()<.3: u=np.round(rng.normal(size=len(u))*.8)+np.eye(len(u))[0]*1e-0
        nu=np.linalg.norm(u); u=u/nu if nu>0 else np.eye(len(u))[0]; pts.append(np.concatenate([[gx],rho*u] if t==0 else [[gx,p2],rho*u]))
    H=np.array([[K(x,w,a,b) for b in pts] for a in pts]); low.append(np.linalg.eigvalsh((H+H.T)/2)[0]/np.trace(H)); sym=max(sym,np.abs(H-H.T).max())
    H2=np.array([[K(w,x,a,b) for b in pts[:12]] for a in pts[:12]]); sym=max(sym,np.abs(H2-H[:12,:12]).max())
print('PSD on 90 random points for each of %d fixed pairs: smallest eigenvalue/trace %.1e ; symmetry defect %.1e'%(len(TAB),min(low),sym))
