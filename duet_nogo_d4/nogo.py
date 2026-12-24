# nogo.py : rigorous (Arb ball arithmetic) check that no three-point kernel is exact in R^d, for EVERY d >= 4.  pip install python-flint
from flint import arb, fmpq, ctx
ctx.prec=200
pi=arb.pi(); A=[pi*5/180, pi*52/1800]                      # the two radii: 5 deg and 5.2 deg
# certificate, integers over 10^5.  a_i = side A[i], b_i = side 90deg-A[i], n = side 90deg
LAM={'a0 b0 b0':2762,'a0 b0 b1':4154,'a0 b1 b1':3057,'a1 b0 b0':5832,'a1 b0 b1':2050,'a1 b0 n0':60654,'a1 b1 b1':4805,'b0 b0 b1':10369,'b0 b1 b1':3309,'b1 b1 b1':3006}
Y0=[[12622,3597],[3597,12596]]; Yp=[[223,267],[267,140]]; S=10**5
def forced(d):
    C=pi/2-pi/(2*d); psi=lambda t:pi/2*t.sin()*t.sin()-t; tau=lambda t:arb(d-2)/2*psi(t); s=lambda t:pi/4-t+tau(t)
    l0=lambda a:tau(a)/2-a                                                   # <f_x, xi(a,u)>
    Q=lambda a,c:(1-c*c)*psi(a)/2+c*c*(a-tau(a)*3/2)                         # <f_n, xi(a,u)> , n perp x, c=<n,u>
    G0=[[s(abs(a-b)) -s(a)-s(b)+s(arb(0)) for b in A] for a in A]; Gp=[[s(a+b)-s(a)-s(b)+s(arb(0)) for b in A] for a in A]
    return C,l0,Q,G0,Gp
def triple(d,name):          # F = const - sum coef*Gamma_ij(arccos c)
    C,l0,Q,_,_=forced(d); t=[(x[0],int(x[1])) for x in name.split()]; th=[A[i] if k=='a' else pi/2-A[i] if k=='b' else pi/2 for k,i in t]
    x=[arb(0) if k=='n' else y.cos() for (k,_),y in zip(t,th)]
    assert 1-x[0]*x[0]-x[1]*x[1]-x[2]*x[2]+2*x[0]*x[1]*x[2]>0        # the triangle exists and is non-coplanar
    F=3*C-th[0]-th[1]-th[2]; L=[]
    for o,i,j in((0,1,2),(1,0,2),(2,0,1)):
        c=(x[o]-x[i]*x[j])/th[i].sin()/th[j].sin(); (k,p),(l,q)=sorted((t[i],t[j])); a,b=A[p],A[q]
        if k+l=='ab': F-=C-pi/2+Q(a,c)-l0(b); L.append((p,q,-c,-1))
        elif k+l=='bb': F-=C-pi/2*(1-c*c)-Q(a,c)-Q(b,c); L.append((p,q,c,1))
        elif k+l=='an': F-=C-pi/2+Q(a,c)
        elif k+l=='bn': F-=C-pi/2*(1-c*c)-Q(a,c)
    return F,L
def value(d):
    _,_,_,G0,Gp=forced(d); return (sum(l*triple(d,k)[0] for k,l in LAM.items())+sum(Y0[i][j]*G0[i][j]+Yp[i][j]*Gp[i][j] for i in(0,1) for j in(0,1)))/S
v4,v5=value(4),value(5)
print('value(d=4) =',v4.str(12)); print('slope in d =',(v5-v4).str(12)); assert v4<0 and v5-v4<0
print('affinity check, value(9)-value(4)-5*slope =',(value(9)-v4-5*(v5-v4)).str(5))
terms=[(i,j,c,l*s) for k,l in LAM.items() for i,j,c,s in triple(4,k)[1]]
# modes 0..M1 : L_m + Y0 + (-1)^m Yp positive definite.  Legendre by recurrence in 6000-bit balls
M1=3000; ctx.prec=6000; pi=arb.pi(); A=[pi*5/180, pi*52/1800]; terms=[(i,j,c,l*s) for k,l in LAM.items() for i,j,c,s in triple(4,k)[1]]
P0=[arb(1)]*len(terms); P1=[t[2] for t in terms]; worst=None
for m in range(M1+1):
    P=P0 if m==0 else P1
    M=[[arb(Y0[i][j]+(-1)**m*Yp[i][j]) for j in(0,1)] for i in(0,1)]
    for (i,j,c,w),p in zip(terms,P): M[i][j]+=p*w/2; M[j][i]+=p*w/2
    det=M[0][0]*M[1][1]-M[0][1]*M[0][1]; tr=M[0][0]+M[1][1]; assert M[0][0]>0 and det>0, m
    r=float(det/tr)/S; worst=min(worst or (r,m),(r,m))
    if m>=1: P0,P1=P1,[((2*m+1)*c*b-m*a)/(m+1) for a,b,(_,_,c,_) in zip(P0,P1,terms)]
print('modes 0..%d positive definite; smallest det/trace = %.3e at m = %d'%(M1,*worst))
# modes m > M1 : Bernstein |P_m(cos D)| < sqrt(2/(pi (m+1/2) sin D))
b=sum(abs(w)*(2/(pi*(arb(M1)+1.5)*(1-c*c).sqrt())).sqrt() for _,_,c,w in terms)
for sg in(1,-1):
    M=[[arb(Y0[i][j]+sg*Yp[i][j]) for j in(0,1)] for i in(0,1)]; lo=(M[0][0]*M[1][1]-M[0][1]*M[0][1])/(M[0][0]+M[1][1]); assert lo>b
print('tail bound %.4f < %.4f : all modes m > %d positive definite'%(float(b)/S,float(lo)/S,M1)); print('CERTIFICATE VERIFIED')
