"""Independent float transcription of the Lean definitions (Kernel.lean, Master.lean) vs src/ft4.py, and sampled deficit."""
import os; os.environ.setdefault("OPENBLAS_NUM_THREADS","1")
import sys, numpy as np; sys.path.insert(0,'src'); import ft4
V,C,R=[np.rint(x*6000) for x in (ft4.V,ft4.C,ft4.R)]; h=np.pi/8
hat=lambda t:np.maximum(0,1-abs(t)); ramp=lambda t:np.clip(t,0,1); br=lambda p,q:np.minimum(p,q)-p*q
lin=lambda T,d:sum(T[k]*hat(d-k) for k in range(9)); lay=lambda i:i if i<=1 else 3-i
loc=lambda i,a:ramp(a-i) if i<=1 else 1-ramp(a-i); sgn=lambda i:1 if i<=1 else -1
turn=lambda i,j,d:d if (i<=1)==(j<=1) else 8-d
def cellK(a,b,d):
    m=sum(hat(a-i)*hat(b-j)*lin(V[i,j],d) for i in range(5) for j in range(5))
    n=sum(sgn(i)*sgn(j)/4*(br(loc(i,a),loc(j,b))*lin(C[lay(i),lay(j)],turn(i,j,d))+br(loc(i,a),1-loc(j,b))*lin(R[lay(i),lay(j)],turn(i,j,d))) for i in range(4) for j in range(4))
    return np.pi/6000*(m+n)
rng=np.random.default_rng(1); N=200000
a,b=rng.uniform(0,4,(2,N)); d=rng.uniform(0,8,N)
print('max |cellK - ft4.K|', abs(cellK(a,b,d)-ft4.K(a*h,b*h,d*h)).max(), flush=True)
dot=lambda p,q:(p*q).sum(1); th=lambda p,q:np.arccos(np.minimum(1,abs(dot(p,q)))); sg=lambda t:np.where(t>=0,1,-1)
def proj(x,y): c=dot(x,y); return (sg(c)[:,None])*(y-c[:,None]*x)
def ker(x,y,z):
    p,q=proj(x,y),proj(x,z); D=np.arccos(np.clip(dot(p,q)/(np.linalg.norm(p,axis=1)*np.linalg.norm(q,axis=1)),-1,1))
    return cellK(th(x,y)/h,th(x,z)/h,D/h)
F=lambda x,y,z:np.pi-th(x,y)-th(y,z)-th(x,z)-ker(x,y,z)-ker(y,x,z)-ker(z,x,y)
U=lambda n:(lambda v:v/np.linalg.norm(v,axis=1)[:,None])(rng.normal(size=(n,3)))
P=[U(N) for _ in range(3)]; s=[-1,1]*(N//2)
f=F(*P); print('deficit on random triples: min',f.min()); print('line invariance', abs(f-F(-P[0],np.array(s)[:,None]*P[1],P[2])).max())
t=rng.uniform(0,np.pi,(3,N)); print('max |deficit| coplanar',abs(F(*[np.stack([np.cos(u),np.sin(u),0*u],1) for u in t])).max())
e=np.tile([0,0,1.],(N,1)); print('max |deficit| orthogonal apex',abs(F(e,*[np.stack([np.cos(u),np.sin(u),0*u],1) for u in t[:2]])).max())
