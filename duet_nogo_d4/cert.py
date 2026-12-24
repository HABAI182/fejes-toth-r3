# From-scratch finite problem. Unknown: Gamma_ij(Delta)=<xi(a_i,u),xi(a_j,v)>, xi(a,u)=f_{a,u}-f_x, Legendre modes S^m >= 0 (3x3).
import numpy as np, sys, clarabel, scipy.sparse as sp, json
from itertools import combinations_with_replacement as cwr
pi=np.pi
def leg(M,c):
    P=[np.ones_like(c),c]
    for m in range(1,M): P.append(((2*m+1)*c*P[m]-m*P[m-1])/(m+1))
    return np.array(P[:M+1])
psi=lambda t:pi/2*np.sin(t)**2-t
def data(d,R):
    C=pi/2-pi/(2*d);tau=lambda t:(d-2)/2*psi(t);s=lambda x:pi/4-abs(x)+tau(abs(x))
    n=len(R);S=np.array([s(x) for x in R]);G0=np.array([[s(a-b)-s(a)-s(b)+s(0) for b in R] for a in R]);Gp=np.array([[s(a+b)-s(a)-s(b)+s(0) for b in R] for a in R])
    return C,tau,G0,Gp
def Qf(d,a,c2):  # <f_n,f_{a,u}> - (C-pi/2), n.u^2=c2
    return (1-c2)*psi(a)/2+c2*(a-1.5*(d-2)/2*psi(a))
def triples(R):
    n=len(R);lab=[('a',i) for i in range(n)]+[('b',i) for i in range(n)]+[('n',0)];val={('a',i):R[i] for i in range(n)}|{('b',i):pi/2-R[i] for i in range(n)}|{('n',0):pi/2};out=[]
    for t in cwr(lab,3):
        x=[0. if l[0]=='n' else np.cos(val[l]) for l in t]
        if sum(l[0]=='n' for l in t)>=2: continue
        for sg in (1,-1):
            if sg<0 and x[0]*x[1]*x[2]==0: continue
            if 1-sum(z*z for z in x)+2*sg*x[0]*x[1]*x[2]>1e-9: out.append((t,sg))
    return out,val
def rowof(d,R,t,sg,val):
    """ returns const, list of (i,j,cosDelta,coef) with  F = const - sum coef*Gamma_ij(Delta) >= 0 """
    C,tau,_,_=data(d,R);ang=[val[l] for l in t];x=[0. if l[0]=='n' else np.cos(val[l]) for l in t];F=3*C-sum(ang);L=[];l0=lambda a:-a+tau(a)/2
    for o,i,j in ((0,1,2),(1,0,2),(2,0,1)):
        p,q=t[i],t[j];c=(sg*x[o]-x[i]*x[j])/np.sin(ang[i])/np.sin(ang[j])
        if p[0]>q[0]: p,q=q,p
        k=p[0]+q[0];a=R[p[1]];b=R[q[1]]
        if k=='aa': K=C+l0(a)+l0(b);L.append((p[1],q[1],c,1.))
        elif k=='ab': K=C-pi/2+Qf(d,a,c*c)-l0(b);L.append((p[1],q[1],-c,-1.))
        elif k=='bb': K=C-pi/2*(1-c*c)-Qf(d,a,c*c)-Qf(d,b,c*c);L.append((p[1],q[1],c,1.))
        elif k=='an': K=C-pi/2+Qf(d,a,c*c)
        elif k=='bn': K=C-pi/2*(1-c*c)-Qf(d,a,c*c)
        elif k=='nn': K=C-pi/2*(1-c*c)
        F-=K
    return F,L
def solve(d,R,M):
    n=len(R);iu=[(p,q) for q in range(n) for p in range(q+1)];l=len(iu);wt=np.array([1 if p==q else 2**.5 for p,q in iu]);pos={pq:i for i,pq in enumerate(iu)}
    T,val=triples(R);_,_,G0,Gp=data(d,R);nm=M+3;nv=l*nm+1   # modes 0..M, inf-even, inf-odd
    A=np.zeros((len(T),nv));b=np.zeros(len(T))
    for r,(t,sg) in enumerate(T):
        F,L=rowof(d,R,t,sg,val);b[r]=F;A[r,-1]=1
        for i,j,c,co in L:
            e=pos[min(i,j),max(i,j)];P=leg(M,np.array(c));A[r,e:l*(M+1):l]+=co*P*(1 if i==j else 1/2**.5)
    E=np.zeros((2*l,nv));rhs=np.r_[[G0[pq] for pq in iu]*wt,[Gp[pq] for pq in iu]*wt]
    for m in range(nm):
        si=(-1)**m if m<=M else (1 if m==M+1 else -1)
        E[:l,m*l:(m+1)*l]=np.eye(l);E[l:,m*l:(m+1)*l]=si*np.eye(l)
    q=np.zeros(nv);q[-1]=-1;st=clarabel.DefaultSettings();st.verbose=False;st.tol_gap_abs=st.tol_gap_rel=st.tol_feas=1e-10
    AA=sp.vstack([sp.csc_matrix(E),sp.csc_matrix(A),sp.hstack([-sp.eye(l*nm),sp.csc_matrix((l*nm,1))])]).tocsc()
    sol=clarabel.DefaultSolver(sp.csc_matrix((nv,nv)),q,AA,np.r_[rhs,b,np.zeros(l*nm)],[clarabel.ZeroConeT(2*l),clarabel.NonnegativeConeT(len(T))]+[clarabel.PSDTriangleConeT(n)]*nm,st).solve()
    z=np.array(sol.z);y=z[:2*l]/np.r_[wt,wt];Y0=np.zeros((n,n));Yp=np.zeros((n,n))
    for i,(p,q_) in enumerate(iu): Y0[p,q_]=Y0[q_,p]=y[i];Yp[p,q_]=Yp[q_,p]=y[l+i]
    return sol.x[-1],str(sol.status),T,z[2*l:2*l+len(T)],Y0,Yp
def dualval(d,R,T,lam,Y0,Yp):   # sum lam F_const + <Y0,G0>+<Yp,Gp>  : upper bound for t*sum(lam)
    _,val=triples(R);_,_,G0,Gp=data(d,R);return sum(l*rowof(d,R,t,sg,val)[0] for l,(t,sg) in zip(lam,T))+(Y0*G0).sum()+(Yp*Gp).sum()
if __name__=="__main__":
    M=int(sys.argv[1])
    for spec in sys.argv[2:]:
        R=np.radians([float(x) for x in spec.split(',')])
        for d in (4,5,8):
            t,st,T,lam,Y0,Yp=solve(d,R,M);print(spec,'d',d,st,'t*=%.4e'%t,'active',(lam>1e-6).sum(),'dual value at d=4,5,8,20:',['%.3e'%dualval(e,R,T,lam,Y0,Yp) for e in (4,5,8,20)],flush=True)
