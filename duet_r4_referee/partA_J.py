# partA_J.py - tests of the forced identities J1-J6 that do not assume them.   numpy only
import numpy as np
pi=np.pi; rng=np.random.default_rng(7)
def canon(x,y,z,N):
    """O(d)-orbit label of (x;{y,z}); plane lines are ints mod 2N (step 90/N deg), perpendicular lines are 'e0','e1',..."""
    L=2*N
    def rel(p,q):
        if p==q: return 0
        if isinstance(p,str) or isinstance(q,str): return 1
        return 1 if (p-q)%L==N else 2
    r=(rel(x,y),rel(x,z),rel(y,z))
    if 2 not in r: return ('orthogonal/equal',)+min((r[0],r[1],r[2]),(r[1],r[0],r[2]))
    forms=[]
    for s in(1,-1):
        for y2,z2 in((y,z),(z,y)):
            o=next(p for p in(x,y2,z2) if not isinstance(p,str))
            forms.append(tuple('e' if isinstance(p,str) else str(s*(p-o)%L) for p in(x,y2,z2)))
    return min(forms)
def uniq(N,d,gleason):
    h=pi/2/N; L=2*N; C=(d-1)*pi/2/d; idx={}; rows=[]; rhs=[]
    var=lambda x,y,z: idx.setdefault(canon(x,y,z,N),len(idx))
    es=['e%d'%i for i in range(d-2)]; pts=list(range(L))+es
    def T(p,q):
        if p==q: return 0.
        if isinstance(p,str) or isinstance(q,str): return pi/2
        D=(p-q)%L; return min(D,L-D)*h
    def add(terms,b):
        r={}
        for v,w in terms: r[v]=r.get(v,0)+w
        rows.append(r); rhs.append(b)
    for x in pts:
        for y in pts:
            for z in pts: add([(var(x,y,z),1),(var(y,x,z),1),(var(z,x,y),1)],3*C-T(x,y)-T(y,z)-T(x,z))
            for k in range(N):                      # mu = (1/2d)(cross through x + cross k) + (1/d) sum e_i : equality measure containing x
                cr=[k,k+N]+([k,k+N] if isinstance(x,str) else [x,(x+N)%L])
                add([(var(x,y,p),1) for p in cr]+[(var(x,y,e),2) for e in es],0.)
    if gleason:
        for a in range(L): add([(var('e0',0,a),1)],C-pi/2*np.sin(T(0,a))**2)     # J2
    M=np.zeros((len(rows),len(idx)))
    for i,r in enumerate(rows):
        for v,w in r.items(): M[i,v]=w
    sol,_,rk,_=np.linalg.lstsq(M,np.array(rhs),rcond=1e-10); err=np.abs(M@sol-rhs).max(); N0=np.linalg.svd(M)[2][rk:]
    psi=lambda t:pi/2*np.sin(t)**2-t; tau=lambda t:(d-2)/2*psi(t); free=n=0; bad=0
    for y in range(L):
        for z in range(L):
            v=var(0,y,z)
            if len(N0) and np.abs(N0[:,v]).max()>1e-8: free+=1; continue
            bad=max(bad,abs(C-T(y,z)-.5*(tau(T(0,y))+tau(T(0,z)))+tau(T(y,z))-sol[v])); n+=1
        v=var(y,'e0',0); w=C-pi/2+psi(T(y,0))/2                                 # J4: K_n(e,n')
        if not(len(N0) and np.abs(N0[:,v]).max()>1e-8): bad=max(bad,abs(w-sol[v])); n+=1
        else: free+=1
    return 'free parameters %d, residual %.0e, undetermined values %d, determined %d, max |J4,J5 - solution| %.0e'%(len(idx)-rk,err,free,n,bad)
print('TEST 1  linear algebra: equality on supports + K_x mu=0, crosses in a plane and d-2 perpendicular lines')
for d in(4,5,6):
    for N in(6,8):
        print(' d=%d step %5.2f  no Gleason : %s'%(d,90/N,uniq(N,d,False))); print('                  with J2    : %s'%uniq(N,d,True))
# ---- TEST 2: explicit Hilbert-space model with J2,J6 and arbitrary extra part; compares triple slacks with partA.triple
import partA as P
def model(d,seed):
    r=np.random.default_rng(seed); C=(d-1)*pi/2/d; tau=lambda t:(d-2)/2*(pi/2*np.sin(t)**2-t); psi=lambda t:pi/2*np.sin(t)**2-t
    A=[pi/36,pi*52/1800]; beta=np.sqrt(pi/(2*d*(d-1))); W=r.normal(size=(6,2)); deg=[1,2,3,4,5,7]
    def fn(n): return np.concatenate([np.sqrt(pi/2)*(np.outer(n,n)-np.eye(d-1)/(d-1)).ravel(),[beta]])
    fx=np.zeros((d-1)**2+1); fx[-1]=-(d-1)*beta
    def par(i,u):   # component of xi(a_i,u) in span{f_x,f_n}, solved from <f_n,xi>=Q
        a=A[i]; q0=psi(a)/2; q1=a-1.5*tau(a); al=(q1-q0)/np.sqrt(pi/2); be=(q0+(q1-q0)/(d-1))/beta
        return np.concatenate([al*(np.outer(u,u)-np.eye(d-1)/(d-1)).ravel(),[be]])
    def Gam(i,u,j,v):        # full Gamma = parallel part + random PSD part sum_deg W W (u.v)^deg
        return par(i,u)@par(j,v)+sum(W[k,i]*W[k,j]*(u@v)**deg[k] for k in range(6))
    def K(x,y,z):
        def dec(y):
            c=x@y; y=y if c>=0 else -y; c=abs(c); t=np.arccos(min(1,c)); w=y-c*x; u=w/np.linalg.norm(w); B=B0(x); u=B@u
            for i in(0,1):
                if abs(t-A[i])<1e-9: return fx,[(i,u,1)]
                if abs(t-(pi/2-A[i]))<1e-9: return fn(u),[(i,-u,-1)]
            return fn(u),[]
        def B0(x):
            Q=np.linalg.qr(np.column_stack([x,np.random.default_rng(3).normal(size=(d,d-1))]))[0]; return Q[:,1:].T
        (p,X),(q,Y)=dec(y),dec(z); v=p@q
        for i,u,s in X: v+=s*(q@par(i,u))
        for i,u,s in Y: v+=s*(p@par(i,u))
        for i,u,s in X:
            for j,w,t in Y: v+=s*t*Gam(i,u,j,w)
        return v
    G=lambda i,j,c: Gam(i,np.eye(d-1)[0],j,c*np.eye(d-1)[0]+np.sqrt(1-c*c)*np.eye(d-1)[1])
    return K,G,C
worst=0
for d in(4,5,7):
    K,G,C=model(d,d); D_=P.D(d)
    for name in P.LAM:
        s=[(w[0],int(w[1])) for w in name.split()]; t=[float(P.ang(q).mid()) for q in s]; X=[np.cos(q) if s[k][0]!='n' else 0. for k,q in enumerate(t)]
        g=np.array([[1,X[0],X[1]],[X[0],1,X[2]],[X[1],X[2],1]]); L=np.linalg.cholesky(g); R=np.linalg.qr(rng.normal(size=(d,d)))[0]
        x,y,z=[R@np.concatenate([row,np.zeros(d-3)]) for row in L]
        F=3*C-sum(t)-K(x,y,z)-K(y,x,z)-K(z,x,y)
        const,T=P.triple(D_,name); F2=float(const.mid())+sum(w*G(i,j,float(c.mid())) for i,j,c,w in T); worst=max(worst,abs(F-F2))
print('TEST 2  slack of the 10 triples from explicit vectors vs symbolic const+sum coef*Gamma (d=4,5,7): max difference %.1e'%worst)
