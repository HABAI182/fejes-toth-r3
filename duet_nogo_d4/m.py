# three-point kernel model on S^{d-1}, all forced equalities built in exactly.
import numpy as np, sys, time, clarabel, scipy.sparse as sp
pi=np.pi
def geg(d,M,x):  # normalised zonal harmonics on S^{d-2}, P_m(1)=1
    lam=(d-3)/2; P=[np.ones_like(x),x]
    for m in range(1,M): P.append(((2*m+2*lam)*x*P[m]-m*P[m-1])/(m+2*lam))
    return P[:M+1]
class Model:
    def __init__(s,d,N,M,cusp=True,brM=None):
        s.d,s.N,s.M=d,N,M; s.h=pi/4/N; h=s.h
        s.C=pi*(d-1)/2/d; s.kq=pi/2*(d-2)/(d-1); s.kap=(d-2)*pi/8
        n=np.arange(N+1)*h; s.n=n
        # bump norms: bump = cos2a - chord; eta=(2/d) int bump'^2
        x,w=np.polynomial.legendre.leggauss(40)
        ec,es=[],[]
        for i in range(N):
            a=n[i]+h*(x+1)/2; W=w*h/2
            sc=(np.cos(2*n[i+1])-np.cos(2*n[i]))/h; ss=(np.sin(2*n[i+1])-np.sin(2*n[i]))/h
            ec.append(2/d*(W*(-2*np.sin(2*a)-sc)**2).sum()); es.append(2/d*(W*(2*np.cos(2*a)-ss)**2).sum())
        s.ec,s.es=np.array(ec),np.array(es)
        # features even: hat_0..hat_{N-1}, bump ; odd: hat_1..hat_N, bump
        ne=n[:N]; c=np.r_[np.cos(2*ne),np.ones(N)]; lin=np.r_[pi/4-ne,np.zeros(N)]
        sv=d/2*lin-s.kap*c; tv=(d-2)/2*(lin-pi/4*c); v=sv-tv/2; b=-tv/2-sv+v/(d-1)
        G=np.zeros((2*N,2*N)); G[:N,:N]=d/2*(pi/4-np.maximum.outer(ne,ne)); G[range(N,2*N),range(N,2*N)]=1/s.ec
        G-=s.kap*np.outer(c,c)+np.outer(v,v)/s.C+np.outer(b,b)/s.kq
        s.null=abs(G[0]).max(); s.Ge=G[1:,1:]
        no=n[1:]; S=np.r_[np.sin(2*no),np.ones(N)]
        G=np.zeros((2*N,2*N)); G[:N,:N]=d/2*np.minimum.outer(no,no); G[range(N,2*N),range(N,2*N)]=1/s.es
        s.Go=G-s.kap*np.outer(S,S)
        s.ev=[m for m in range(0,M+1,2)]; s.od=[m for m in range(1,M+1,2)]
        # cusp tails
        x,w=np.polynomial.legendre.leggauss(4000); D=(x+1)*pi/2; W=w*np.sin(D)**(d-3); W/=W.sum()
        P=geg(d,M,np.cos(D)); av=(W*np.sin(D)).sum(); fe=1-np.sin(D)/av; fo=1-2*D/pi
        s.av=av
        s.ce=np.array([(W*fe*P[m]).sum()/(W*P[m]**2).sum() for m in s.ev]); s.co=np.array([(W*fo*P[m]).sum()/(W*P[m]**2).sum() for m in s.od])
        s.nAe,s.nAo=len(s.ev)+1,len(s.od)+1
        # variables: E^m for m in ev (tail eliminated), alpha_i^m ; same for odd ; t
        s.ke,s.ko=2*N-1,2*N
        s.blocks=[('E',s.ke,s.Ge,len(s.ev)),('O',s.ko,s.Go,len(s.od))]+[('a',1,None,len(s.ev)) for _ in range(N)]+[('o',1,None,len(s.od)) for _ in range(N)]
        s.tri={}
        for k in {s.ke,s.ko}:
            iu=np.triu_indices(k);o=np.lexsort((iu[0],iu[1]));iu=(iu[0][o],iu[1][o]);s.tri[k]=(iu,np.where(iu[0]==iu[1],1,2**.5))
        s.nE=len(s.tri[s.ke][1]);s.nO=len(s.tri[s.ko][1])
        s.off=np.cumsum([0,s.nE*len(s.ev),s.nO*len(s.od),N*len(s.ev),N*len(s.od)]); s.nv=s.off[-1]+1
    def ang(s,D):
        P=geg(s.d,s.M,np.cos(D)); Ae=np.stack([P[m] for m in s.ev],1); Ao=np.stack([P[m] for m in s.od],1)
        te=(1-np.sin(D)/s.av-Ae@s.ce)/(1-s.ce.sum()); to=(1-2*D/pi-Ao@s.co)/(1-s.co.sum())
        return Ae,Ao,te,to
    def feat(s,a):
        f=a>pi/4; a=np.where(f,pi/2-a,a); N,h=s.N,s.h; j=np.minimum((a/h).astype(int),N-1); u=a-j*h; k=len(a); r=np.arange(k)
        H=np.zeros((k,N+1)); H[r,j]=1-u/h; H[r,j+1]=u/h
        bc=np.cos(2*a)-H@np.cos(2*s.n); bs=np.sin(2*a)-H@np.sin(2*s.n)
        E=np.zeros((k,2*N)); E[:,:N]=H[:,:N]; E[r,N+j]=bc; O=np.zeros((k,2*N)); O[:,:N]=H[:,1:]; O[r,N+j]=bs
        return np.where(f,-1.,1.),j,u,bc,bs,E[:,1:],O
    def K(s,a,b,D):   # returns const, rows
        d=s.d; tau=lambda t:(d-2)/2*(pi/2*np.sin(t)**2-t); S=lambda t:pi/4-t+tau(t); V=lambda t:S(t)-tau(t)/2; B=lambda t:-tau(t)/2-S(t)+V(t)/(d-1)
        P2=((d-1)*np.cos(D)**2-1)/(d-2); C=s.C
        k0=.25*(C+2*(C-pi/2)+C-pi/2*np.sin(D)**2)
        k0=k0+.5*(V(b)*(1-1/(d-1))+B(b)*P2)+.5*(V(a)*(1-1/(d-1))+B(a)*P2)+V(a)*V(b)/C+B(a)*B(b)*P2/s.kq
        ea,ja,ua,ca,sa,Ea,Oa=s.feat(a); eb,jb,ub,cb,sb,Eb,Ob=s.feat(b); Ae,Ao,te,to=s.ang(D); sg=ea*eb
        k0=k0+sg*te*np.einsum('ij,jk,ik->i',Ea,s.Ge,Eb)+to*np.einsum('ij,jk,ik->i',Oa,s.Go,Ob)
        same=ja==jb; br=d/2*(np.minimum(ua,ub)-ua*ub/s.h); be=same*sg*(br-ca*cb/s.ec[ja]); bo=same*(br-sa*sb/s.es[ja])
        k0=k0+be*te+bo*to
        n=len(a); X=np.zeros((n,s.nv-1)); o=s.off
        for (A,t,F1,F2,c0,g) in ((Ae,te,Ea,Eb,o[0],sg),(Ao,to,Oa,Ob,o[1],1.)):
            (iu,wt)=s.tri[F1.shape[1]]; Q=(F1[:,iu[0]]*F2[:,iu[1]]+F1[:,iu[1]]*F2[:,iu[0]])/2*wt; Q=Q*np.reshape(g*np.ones(n),(n,1)); l=len(wt)
            for m in range(A.shape[1]): X[:,c0+m*l:c0+(m+1)*l]=Q*(A[:,m]-t)[:,None]
        r=np.arange(n)
        for m in range(len(s.ev)): X[r,o[2]+ja*len(s.ev)+m]=be*(Ae[:,m]-te)
        for m in range(len(s.od)): X[r,o[3]+ja*len(s.od)+m]=bo*(Ao[:,m]-to)
        return k0,X
    def solve(s,A,b,w,cap=1.0):  # A u + t w <= b ; maximise t
        nv=s.nv;o=s.off;rows=[];rhs=[];cones=[]
        rows.append(sp.csc_matrix(np.c_[A,w]));rhs.append(b);cones.append(clarabel.NonnegativeConeT(len(A)))
        r=sp.lil_matrix((1,nv)); r[0,nv-1]=1; rows.append(r.tocsc()); rhs.append([cap]); cones.append(clarabel.NonnegativeConeT(1))
        for c0,k,G,cnt in ((o[0],s.ke,s.Ge,len(s.ev)),(o[1],s.ko,s.Go,len(s.od))):
            iu,wt=s.tri[k];l=len(wt)
            for m in range(cnt): rows.append(sp.hstack([sp.csc_matrix((l,c0+m*l)),-sp.eye(l),sp.csc_matrix((l,nv-c0-(m+1)*l))]));rhs.append(np.zeros(l));cones.append(clarabel.PSDTriangleConeT(k))
            rows.append(sp.hstack([sp.csc_matrix((l,c0))]+[sp.eye(l)]*cnt+[sp.csc_matrix((l,nv-c0-cnt*l))]));rhs.append(G[iu]*wt);cones.append(clarabel.PSDTriangleConeT(k))
        na=o[4]-o[2]; rows.append(sp.hstack([sp.csc_matrix((na,o[2])),-sp.eye(na),sp.csc_matrix((na,1))]));rhs.append(np.zeros(na));cones.append(clarabel.NonnegativeConeT(na))
        L=sp.lil_matrix((2*s.N,nv))
        for i in range(s.N):
            L[i,o[2]+i*len(s.ev):o[2]+(i+1)*len(s.ev)]=1; L[s.N+i,o[3]+i*len(s.od):o[3]+(i+1)*len(s.od)]=1
        rows.append(L.tocsc());rhs.append(np.ones(2*s.N));cones.append(clarabel.NonnegativeConeT(2*s.N))
        q=np.zeros(nv);q[-1]=-1; st=clarabel.DefaultSettings();st.verbose=False;st.max_threads=1
        return clarabel.DefaultSolver(sp.csc_matrix((nv,nv)),q,sp.vstack([sp.csc_matrix(R) for R in rows]).tocsc(),np.concatenate(rhs),cones,st).solve()
def geom(X,Y,Z):
    th=lambda p,q: np.arctan2(np.linalg.norm(np.cross(p,q),axis=-1),abs((p*q).sum(-1)))
    def ang(x,y,z):
        y=y*np.where((x*y).sum(-1)<0,-1,1)[:,None]; z=z*np.where((x*z).sum(-1)<0,-1,1)[:,None]
        n1,n2=np.cross(x,y),np.cross(x,z); return np.arctan2(np.linalg.norm(np.cross(n1,n2),axis=1),(n1*n2).sum(1))
    return th(Y,Z),th(X,Z),th(X,Y),ang(X,Y,Z),ang(Y,X,Z),ang(Z,X,Y)
def rowsum(M,g):
    a,b,c,A,B,Cc=g; k1,R1=M.K(b,c,A);k2,R2=M.K(a,c,B);k3,R3=M.K(a,b,Cc)
    return R1+R2+R3,3*M.C-a-b-c-k1-k2-k3
N_=lambda v:v/np.linalg.norm(v,axis=-1,keepdims=True)
def weight(X,Y,Z,g):
    det=abs(np.einsum('ij,ij->i',X,np.cross(Y,Z)));mx=np.maximum(np.maximum(g[0],g[1]),g[2])
    p,q,r=abs((Y*Z).sum(1)),abs((X*Z).sum(1)),abs((X*Y).sum(1))
    o=np.minimum(np.minimum(np.maximum(q,r),np.maximum(p,r)),np.maximum(p,q)); pqr=np.sort(np.stack([p,q,r]),axis=0)
    cl=(pqr[1]-pqr[0])+pqr[0]*np.sin(np.minimum(np.minimum(g[0],g[1]),g[2]))
    return np.minimum(np.minimum(det/np.maximum(mx,1e-12),o*pqr[2]),cl)
def samp(n,r,smin=-3):
    U=lambda k:N_(r.normal(size=(k,3)));k=n//6;I=np.eye(3);out=[(U(2*k),U(2*k),U(2*k))]
    e=10**r.uniform(smin,0,size=(k,1));X=U(k);s=r.uniform(.02,1,size=(k,1));out.append((X,N_(X+e*r.normal(size=(k,3))),N_(X+s*e*r.normal(size=(k,3)))))
    pt=lambda k:10**r.uniform(smin,-.2,size=(k,3))*r.choice([-1,1],size=(k,3))*(r.random((k,3))<.7)
    out.append(tuple(N_(I[i]+pt(k)) for i in range(3)))
    t=r.uniform(0,pi,size=(k,3));e=10**r.uniform(smin,-.3,size=(k,3));out.append(tuple(N_(np.stack([np.cos(t[:,i]),np.sin(t[:,i]),(e[:,i] if i else 0*t[:,i])],1)) for i in range(3)))
    t=r.uniform(0,pi,size=(k,2));e=pt(k);Z=N_(np.stack([0*e[:,0],0*e[:,0],1+0*e[:,0]],1))
    out.append((Z,)+tuple(N_(np.stack([np.cos(t[:,i]),np.sin(t[:,i]),e[:,i]],1)) for i in range(2)))
    return tuple(np.concatenate([o[i] for o in out]) for i in range(3))
def run(M,TL,seed=0,n0=1500,add=700,wmin=1e-4,smin=-3,verbose=True,cap=1.0):
    r=np.random.default_rng(seed)
    def get(n):
        X=samp(n,r,smin);g=geom(*X);w=weight(*X,g);k=w>wmin;g=tuple(q[k] for q in g);A,b=rowsum(M,g);w=w[k];return A/w[:,None],b/w,g,w
    A,b,_,_=get(n0);t0=time.time()
    while 1:
        sol=M.solve(A,b,np.ones(len(A)),cap);u=np.array(sol.x);A2,b2,g,w=get(20000);v=b2-A2@u[:-1];i=np.argsort(v);bad=(v<u[-1]).sum()
        i=np.concatenate([i[:add//2],i[r.integers(0,max(bad,1),add//2)]])
        if verbose: print(len(A),sol.status,'t=%.5f'%u[-1],'sampled min rel slack %.4f 1%% %.4f'%(v.min(),np.quantile(v,.01)),'%.0fs'%(time.time()-t0),flush=True)
        if time.time()-t0>TL: break
        s=b-A@u[:-1]-u[-1];keep=s<.8;A=np.vstack([A[keep],A2[i]]);b=np.concatenate([b[keep],b2[i]])
    return u,g,v,w
if __name__=="__main__":
    d,N,Mm=map(int,sys.argv[1:4]);TL=float(sys.argv[4]);M=Model(d,N,Mm)
    print('nv',M.nv,'null',M.null,'eig Ge',np.linalg.eigvalsh(M.Ge)[:3],'Go',np.linalg.eigvalsh(M.Go)[:3],'ce min',M.ce.min(),'co min',M.co.min())
    # equality checks
    r=np.random.default_rng(1);t=r.uniform(0,pi,(3,2000));Q=[np.stack([np.cos(q),np.sin(q),0*q],1) for q in t]
    A,b=rowsum(M,geom(*Q));print('coplanar: const',abs(b).max(),'rows',abs(A).max())
    Q[0]=np.tile([0,0,1.],(2000,1));A,b=rowsum(M,geom(*Q));print('pole: const',abs(b).max(),'rows',abs(A).max())
    u,g,v,w=run(M,TL);np.savez(f's_{d}_{N}_{Mm}.npz',u=u)
    for k in np.argsort(v)[:10]: print(np.round(np.degrees([q[k] for q in g]),2),'rel %.4f'%v[k],'w %.4f'%w[k])
