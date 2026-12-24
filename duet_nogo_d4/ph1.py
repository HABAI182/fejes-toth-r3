# Phase 1: energies of measures, target (d-1)pi/(2d)
import numpy as np, itertools as it
from mpmath import mp, mpf, pi as P, gamma, sqrt, quad, cos, sin, asin
mp.dps=25
print('uniform measure: E theta = pi/2 - E arcsin|t|');
for d in range(3,13):
    Z=quad(lambda f:cos(f)**(d-2),[0,P/2]);e=quad(lambda f:f*cos(f)**(d-2),[0,P/2])/Z   # t=sin f, density cos^{d-2}
    print(d,mp.nstr(P/2-e,12),mp.nstr(P*(d-1)/2/d,12),'gap',mp.nstr(P*(d-1)/2/d-(P/2-e),6),'d*E arcsin|t| =',mp.nstr(d*e,8),'(needs >= pi/2=1.5707963)')
def lines(V):
    V=np.array(V,float);V/=np.linalg.norm(V,axis=1)[:,None];o=[]
    for v in V:
        if not any(abs(abs(v@u)-1)<1e-9 for u in o): o.append(v)
    return np.array(o)
E=lambda V:np.arccos(np.clip(abs(V@V.T),0,1)).mean()
def D(n): return [[s*(k==i)+t*(k==j) for k in range(n)] for i in range(n) for j in range(i) for s in(1,-1) for t in(1,-1)]
def cube(n): return list(it.product((1,-1),repeat=n))
def A(n): return [[(k==i)-(k==j) for k in range(n+1)] for i in range(n+1) for j in range(n+1) if i!=j]
def simp(n): return np.eye(n+1)-1/(n+1)
ph=(1+5**.5)/2
c600=[list(np.eye(4)[i]) for i in range(4)]+[[x/2 for x in v] for v in cube(4)]
even=[p for p in it.permutations(range(4)) if sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))%2==0]
for p in even:
    for s in cube(3):
        v=[ph/2*s[0],.5*s[1],1/ph/2*s[2],0];c600.append([v[p[i]] for i in range(4)])
E8=D(8)+[v for v in cube(8) if np.prod(v)>0]; E8n=[np.array(v)/2**.5/ (1 if abs(np.array(v)).sum()==2 else 2) for v in E8]
r=np.array(E8n[0]);E7=[v for v in E8n if abs(v@r)<1e-9]; r2=[v for v in E8n if abs(v@r+.5)<1e-9][0];E6=[v for v in E7 if abs(v@r2)<1e-9]
eq28=[[3 if k in(i,j) else -1 for k in range(8)] for i in range(8) for j in range(i)]   # 28 equiangular in R^7
S={4:{'24-cell (D4 roots)':D(4),'600-cell':c600,'4-simplex':simp(4),'A4':A(4),'F4 (D4+dual)':[np.array(v)/2**.5 for v in D(4)]+[np.array(v)/2 for v in cube(4)]+list(np.eye(4)),'tesseract':cube(4)},
 5:{'D5':D(5),'cube':cube(5),'half-cube (16 equiang. +-)':[v for v in cube(5) if np.prod(v)>0],'A5':A(5),'B5':[np.array(v)/2**.5 for v in D(5)]+list(np.eye(5))},
 6:{'E6':E6,'D6':D(6),'cube':cube(6),'A6':A(6),'16 equiangular':[v for v in cube(6) if np.prod(v)>0][:32]},
 7:{'E7':E7,'28 equiangular':eq28,'D7':D(7),'cube':cube(7)},8:{'E8':E8n,'D8':D(8),'cube':cube(8),'A8':A(8)}}
for d in S:
    T=(d-1)*np.pi/2/d;print('d',d,'target %.6f'%T)
    for k,V in S[d].items():
        L=lines(V);print('   %-28s rank %d lines %4d  mean angle %.6f  gap %.6f'%(k,np.linalg.matrix_rank(L,tol=1e-6),len(L),E(L),T-E(L)))
