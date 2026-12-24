# exact finite necessary condition: radial set A (angles in (0,45deg], closed under a->90-a, plus 90), all modes m<=M plus m=infinity
from m import *
from itertools import combinations_with_replacement as cwr
class Fin:
    def __init__(s,d,rad,M=30,tau=None):
        s.d=d;s.r=np.array(sorted(rad));n=s.nr=len(rad);s.M=M;s.C=pi*(d-1)/2/d;s.kq=pi/2*(d-2)/(d-1);r=s.r
        s.tau=tau or (lambda t:(d-2)/2*(pi/2*np.sin(t)**2-t))
        s.S=lambda t:pi/4-t+s.tau(t);s.V=lambda t:s.S(t)-s.tau(t)/2;s.B=lambda t:-s.tau(t)/2-s.S(t)+s.V(t)/(d-1)
        sg=lambda x:np.where(x<0,-1,1); Sx=lambda x:pi/4-abs(x)+s.tau(abs(x))
        p=Sx(np.subtract.outer(r,r));q=Sx(np.add.outer(r,r)); v,b=s.V(r),s.B(r)
        s.Ge=(p+q)/2-np.outer(v,v)/s.C-np.outer(b,b)/s.kq; s.Go=(p-q)/2
        s.idx=[i for i in range(n) if s.r[i]<pi/4-1e-9]  # even modes vanish at 45
        s.ke,s.ko=len(s.idx),n
        s.ev=list(range(0,M+1,2));s.od=list(range(1,M+1,2)); s.sides=np.r_[r,(pi/2-r)[r<pi/4-1e-9],pi/2]
        s.tri={}
        for k in {s.ke,s.ko}:
            iu=np.triu_indices(k);o=np.lexsort((iu[0],iu[1]));iu=(iu[0][o],iu[1][o]);s.tri[k]=(iu,np.where(iu[0]==iu[1],1,2**.5))
        s.lE=len(s.tri[s.ke][1]);s.lO=len(s.tri[s.ko][1]);s.nv=s.lE*len(s.ev)+s.lO*len(s.od)+1
    def one(s,ka,kb,D):  # feature selectors
        return
    def K(s,a,b,c):   # c=cos angle; a,b arrays from s.sides
        d=s.d;V,B,C=s.V,s.B,s.C;D=np.arccos(np.clip(c,-1,1));P2=((d-1)*c**2-1)/(d-2)
        k=.25*(4*C-pi-pi/2*(1-c**2))+.5*((V(a)+V(b))*(1-1/(d-1))+(B(a)+B(b))*P2)+V(a)*V(b)/C+B(a)*B(b)*P2/s.kq
        n=len(a);X=np.zeros((n,s.nv-1)); P=geg(d,s.M,c); fl=lambda t:np.where(t>pi/4+1e-9,pi/2-t,t); sg=np.where(a>pi/4+1e-9,-1,1)*np.where(b>pi/4+1e-9,-1,1)
        E=lambda t,idx:(abs(fl(t)[:,None]-s.r[idx])<1e-9).astype(float)
        end=(abs(c)>1-1e-12); pinfE=end*1.; pinfO=np.where(c>1-1e-12,1.,np.where(c<-1+1e-12,-1.,0.))
        c0=0
        for idx,G,ms,pin,sgn in ((s.idx,s.Ge,s.ev,pinfE,sg),(list(range(s.nr)),s.Go,s.od,pinfO,np.ones(n))):
            Fa,Fb=E(a,idx),E(b,idx);iu,wt=s.tri[len(idx)];G=G[np.ix_(idx,idx)]
            k=k+sgn*pin*np.einsum('ij,jk,ik->i',Fa,G,Fb); Q=sgn[:,None]*(Fa[:,iu[0]]*Fb[:,iu[1]]+Fa[:,iu[1]]*Fb[:,iu[0]])/2*wt
            for m in ms: X[:,c0:c0+len(wt)]=Q*(P[m]-pin)[:,None];c0+=len(wt)
        return k,X
    def triples(s):
        T=[]
        for t in cwr(s.sides,3):
            p,q,r=np.cos(t)
            p,q,r=[0. if abs(z)<1e-12 else z for z in (p,q,r)]
            for sg in (1,-1):
                if sg==-1 and p*q*r==0: continue
                det=1-p*p-q*q-r*r+2*sg*p*q*r
                if det<1e-9: continue
                if int(p==0)+int(q==0)+int(r==0)>=2: continue
                T.append((*t,sg,det))
        return np.array(T)
    def build(s,T):
        a,b,c,sg,det=T.T;f=lambda x,y,z:(sg*np.cos(x)-np.cos(y)*np.cos(z))/np.sin(y)/np.sin(z)
        k1,A1=s.K(b,c,f(a,b,c));k2,A2=s.K(a,c,f(b,a,c));k3,A3=s.K(a,b,f(c,a,b))
        return A1+A2+A3,3*s.C-a-b-c-k1-k2-k3
    def solve(s,A,b,w,cap=1.):
        nv=s.nv;rows=[sp.csc_matrix(np.c_[A,w])];rhs=[b];cones=[clarabel.NonnegativeConeT(len(A))]
        rows.append(sp.csc_matrix(([1.],([0],[nv-1])),shape=(1,nv)));rhs.append([cap]);cones.append(clarabel.NonnegativeConeT(1));c0=0
        for idx,G,ms in ((s.idx,s.Ge,s.ev),(list(range(s.nr)),s.Go,s.od)):
            iu,wt=s.tri[len(idx)];l=len(wt);G=G[np.ix_(idx,idx)];cnt=len(ms)
            for m in range(cnt): rows.append(sp.hstack([sp.csc_matrix((l,c0+m*l)),-sp.eye(l),sp.csc_matrix((l,nv-c0-(m+1)*l))]));rhs.append(np.zeros(l));cones.append(clarabel.PSDTriangleConeT(len(idx)))
            rows.append(sp.hstack([sp.csc_matrix((l,c0))]+[sp.eye(l)]*cnt+[sp.csc_matrix((l,nv-c0-cnt*l))]));rhs.append(G[iu]*wt);cones.append(clarabel.PSDTriangleConeT(len(idx)));c0+=cnt*l
        q=np.zeros(nv);q[-1]=-1;st=clarabel.DefaultSettings();st.verbose=False;st.max_threads=1
        sol=clarabel.DefaultSolver(sp.csc_matrix((nv,nv)),q,sp.vstack(rows).tocsc(),np.concatenate(rhs),cones,st).solve();s.cones=cones;return sol
if __name__=="__main__":
    d=int(sys.argv[1]);M=int(sys.argv[2])
    for spec in sys.argv[3:]:
        rad=[pi/2/int(spec)*i for i in range(1,int(spec)//2+1)] if ',' not in spec else np.radians([float(x) for x in spec.split(',')])
        m=Fin(d,rad,M);T=m.triples();A,b=m.build(T);t0=time.time();sol=m.solve(A,b,np.ones(len(b)));z=np.array(sol.z)[:len(b)];u=np.array(sol.x)
        print('d',d,'M',M,'spec',spec,'triples',len(T),sol.status,'t* = %.7f'%u[-1],'%.0fs'%(time.time()-t0),flush=True)
        for i in np.argsort(-z)[:12]:
            if z[i]>1e-5: print('    ',np.round(np.degrees(T[i,:3]),2),'sg',T[i,3],'mult %.4f'%z[i])
