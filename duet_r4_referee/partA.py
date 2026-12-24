# partA.py - independent referee check of the d>=4 three-point no-go. pip install python-flint
# Nothing is copied from the submitted verifier except the certificate integers.
# Every K_x(y,z) is evaluated from actual unit vectors by expanding f_y in {f_x, f_n (n perp x), xi(a_i,u)}.
import sys
from flint import arb, arb_mat, ctx
ctx.prec=300
def setup():
    global pi,A,H
    pi=arb.pi(); H=pi/2; A=[pi/36, pi*52/1800]
setup()
LAM={'a0 b0 b0':2762,'a0 b0 b1':4154,'a0 b1 b1':3057,'a1 b0 b0':5832,'a1 b0 b1':2050,'a1 b0 n0':60654,'a1 b1 b1':4805,'b0 b0 b1':10369,'b0 b1 b1':3309,'b1 b1 b1':3006}
Y0=[[12622,3597],[3597,12596]]; Yp=[[223,267],[267,140]]; S=10**5
psi=lambda t:H*t.sin()*t.sin()-t
class D:                                  # forced data in dimension d
    def __init__(s,d): s.d=d; s.C=arb(d-1)*pi/(2*d)
    def tau(s,t): return arb(s.d-2)/2*psi(t)
    def J5(s,ty,tz,tyz): return s.C-tyz-(s.tau(ty)+s.tau(tz))/2+s.tau(tyz)
    def fxfx(s): return s.C
    def fxfn(s): return s.C-H
    def fnfn(s,c2): return s.C-H*(1-c2)                       # J2, c2=cos^2
    def fnfy(s,a,c2):                                          # J6: quadratic in c, pinned by c=0 (J4) and c=1 (J5 with y=u,z=(a,u))
        v0=s.C-H+psi(a)/2; v1=s.J5(H,a,H-a); return v0+c2*(v1-v0)
    def fxfy(s,a): return s.J5(arb(0),a,a)                     # J5 with y=x
    def K(s,ty,tz,c):
        """K_x(y,z), y=(type,i) at polar angle, c=<u,v>.  returns const, list of (i,j,cosDelta,coef) meaning coef*Gamma_ij(cosDelta)"""
        def expand(t):      # f_y = al*f_x + be*f_n(direction u) + ga*xi(a_i, sg*u)
            k,i=t
            return {'a':(1,0,(1,i,1)),'n':(0,1,None),'b':(0,1,(-1,i,-1))}[k]   # b: J3  f(90-a,u)=f_x+f_u-f(a,-u)=f_u-xi(a,-u)
        p,q=expand(ty),expand(tz); c2=c*c; v=arb(0); G=[]
        v+=p[0]*q[0]*s.fxfx()+(p[0]*q[1]+p[1]*q[0])*s.fxfn()+p[1]*q[1]*s.fnfn(c2)
        lx=lambda i:s.fxfy(A[i])-s.fxfx(); ln=lambda i:s.fnfy(A[i],c2)-s.fxfn()
        for P,Q in((p,q),(q,p)):
            if Q[2]: v+=Q[2][0]*(P[0]*lx(Q[2][1])+P[1]*ln(Q[2][1]))
        if p[2] and q[2]: G.append((p[2][1],q[2][1],p[2][2]*q[2][2]*c,p[2][0]*q[2][0]))
        return v,G
def ang(t): return {'a':lambda:A[t[1]],'b':lambda:H-A[t[1]],'n':lambda:H}[t[0]]()
def side(th,t): return t
def triple(D_,name):
    s=[(w[0],int(w[1])) for w in name.split()]; th=[ang(t) for t in s]
    X=[arb(0) if t[0]=='n' else x.cos() for t,x in zip(s,th)]
    # Gram matrix: sides s0=12, s1=13, s2=23 ; build and test determinant
    g=arb_mat([[1,X[0],X[1]],[X[0],1,X[2]],[X[1],X[2],1]]); assert g.det()>0
    const=3*D_.C-sum(th,arb(0)); L=[]
    # vertex with adjacent sides (i,j), opposite o
    for i,j,o in((0,1,2),(0,2,1),(1,2,0)):
        c=(X[o]-X[i]*X[j])/(th[i].sin()*th[j].sin()); assert c*c<1
        v,G=D_.K(s[i],s[j],c); const-=v; L+=[(p,q,cc,-w) for p,q,cc,w in G]
    return const,L        # slack F = const + sum coef*Gamma_ij(cos)
def ends(D_):
    z=arb(0); l=lambda a:D_.fxfy(a)
    G0=[[D_.J5(a,b,abs(a-b))-l(a)-l(b)+D_.C for b in A] for a in A]
    Gp=[[D_.J5(a,b,a+b)-l(a)-l(b)+D_.C for b in A] for a in A]
    return G0,Gp
def total(d):
    D_=D(d); G0,Gp=ends(D_)
    r=sum((l*triple(D_,k)[0] for k,l in LAM.items()),arb(0))
    return (r+sum(Y0[i][j]*G0[i][j]+Yp[i][j]*Gp[i][j] for i in(0,1) for j in(0,1)))/S
def terms():
    D_=D(4); return [(i,j,c,l*w) for k,l in LAM.items() for i,j,c,w in triple(D_,k)[1]]
if __name__=='__main__':
    v=[total(d) for d in range(4,13)]
    print('total at d=4:',v[0].str(15)); print('slope       :',(v[1]-v[0]).str(15))
    print('affine in d up to 12:',all(((v[k]-v[0])-k*(v[1]-v[0])).contains(0) and abs(v[k]-v[0]-k*(v[1]-v[0]))<arb(10)**-70 for k in range(9)))
    assert v[0]<0 and v[1]-v[0]<0
    print('sum of Gamma terms:',len(terms()),' weights sum',sum(LAM.values()))
    # contradiction inequality needs  Z_m := Y0+(-1)^m Yp - sum coef*P_m(c) (sym)  >=0 :  sum lam F + sum_m <Z_m,S_m> + jumps = total
    ctx.prec=128; setup(); T=terms(); M1=int(sys.argv[1]) if len(sys.argv)>1 else 3000
    def lam(M):  # lower bound for smallest eigenvalue
        tr=M[0][0]+M[1][1]; df=M[0][0]-M[1][1]; return (tr-(df*df+4*M[0][1]*M[0][1]).sqrt())/2
    worst=[]
    for m in range(M1+1):
        M=[[arb(Y0[i][j]+(-1)**m*Yp[i][j]) for j in(0,1)] for i in(0,1)]
        for i,j,c,w in T:
            p=w*c.legendre_p(m) if m else arb(w)
            M[i][j]-=p/2; M[j][i]-=p/2
        e=lam(M); assert e>0,(m,e); worst.append((float(e.mid())/S,m))
    worst.sort(); print('modes 0..%d PD, smallest eigenvalues:'%M1,[(round(x,7),m) for x,m in worst[:5]])
    lo=[lam([[arb(Y0[i][j]+sg*Yp[i][j]) for j in(0,1)] for i in(0,1)])/S for sg in(1,-1)]
    print('min eig (Y0+Ypi), (Y0-Ypi):',[x.str(8) for x in lo],' det Ypi =',Yp[0][0]*Yp[1][1]-Yp[0][1]**2)
    n=M1+1
    tails={'Antonov-Kholshevnikov/Lorch m+1/2':lambda c,n:(2/(pi*(n+arb('0.5'))*(1-c*c).sqrt())).sqrt(),
           'classical Bernstein m':lambda c,n:(2/(pi*n*(1-c*c).sqrt())).sqrt(),
           'elementary (Laplace integral) sqrt(pi/2m)/sin':lambda c,n:(pi/(2*n)).sqrt()/(1-c*c).sqrt()}
    # operator norm of the 2x2 sum <= norm of the nonnegative matrix of absolute values
    def tail(f,n):
        B=[[arb(0)]*2 for _ in(0,1)]
        for i,j,c,w in T: b=abs(w)*f(c,n)/2; B[i][j]+=b; B[j][i]+=b
        tr=B[0][0]+B[1][1]; df=B[0][0]-B[1][1]; return (tr+(df*df+4*B[0][1]*B[0][1]).sqrt())/2/S
    for k,f in tails.items():
        need=next(n0 for n0 in range(1,10**6) if tail(f,n0)<min(lo,key=lambda z:float(z.mid())))
        print('%-48s tail at m=%d: %.5f ; closes for all m >= %d'%(k,n,float(tail(f,n).mid()),need))
