# nogo4_verify.py cert.json : RIGOROUS check (Arb balls + exact rationals) that no exact four-point kernel exists in R^d.
# Certificate: integers lam_q on equality quadruples q (4 lines in two orthogonal planes, angles multiples of 90/N deg).
# If an exact kernel existed:  sum_q lam_q * ( 6C_d - sum theta - sum K ) = 0.   We check
#   (1) sum_q lam_q (6C_d - sum theta) < 0      [rational multiple of pi, exact]
#   (2) sum_q lam_q sum K = sum_blocks <A_block, S_block> with A_block positive definite on the space allowed by K_{x,w} mu = 0, so it is >= 0.
import sys, json
from fractions import Fraction as Fr
from flint import arb, fmpq, ctx
from nogo4 import entries, nulls, group, fam_index, coef
ctx.prec=300
Z=json.load(open(sys.argv[1])); N,d=Z['N'],Z['d']; Q=[(tuple(a),tuple(b)) for a,b in Z['quads']]; LAM=Z['lam']; assert all(isinstance(l,int) for l in LAM) and len(Q)==len(LAM)
import itertools
ang=lambda u,v:(lambda t:Fr(min(t,2*N-t),2*N))(abs(u-v)%(2*N))           # angle / pi
tot=Fr(0)
for q,l in zip(Q,LAM): tot+=l*(Fr(3*(d-1),d)-sum(ang(u,v) for S in q for u,v in itertools.combinations(S,2))-Fr(len(q[0])*len(q[1]),2))
print('d=%d N=%d quads %d, max|lam| %d'%(d,N,len(Q),max(map(abs,LAM)))); print('(1) sum lam*(6C-sum theta) = pi * (%s) = %.6g'%(tot if len(str(tot))<60 else 'exact rational',float(tot)*3.141592653589793)); assert tot<0
B=lambda x: arb(fmpq(x.numerator,x.denominator)) if isinstance(x,(Fr,int)) else x
pi=arb.pi(); cos2=lambda k:(pi*(k%(2*N))/(2*N)).cos()**2
def nullbasis(R,act,m):       # exact rational basis (columns) of {v on act : R v = 0}
    M=[[Fr(r[a]) for a in act] for r in R]; piv=[]; r=0
    for c in range(len(act)):
        p=next((i for i in range(r,len(M)) if M[i][c]!=0),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]; pv=M[r][c]; M[r]=[x/pv for x in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]!=0: f=M[i][c]; M[i]=[x-f*y for x,y in zip(M[i],M[r])]
        piv.append(c); r+=1
    free=[c for c in range(len(act)) if c not in piv]; out=[]
    for f in free:
        v=[Fr(0)]*len(act); v[f]=Fr(1)
        for i,c in enumerate(piv): v[c]=-M[i][f]
        out.append(v)
    return out
E=[entries(q,N) for q in Q]; worst=None; nb=0
name=lambda i:i if isinstance(i,str) else i[0]
for t in range(N+1):
    for mode in(0,2,1):
        I,act,R=nulls(t,N,mode,d); 
        if not act: continue
        n=d-1 if t==0 else d-2; m=len(I); pos={k:i for i,k in enumerate(I)}; G=group(t,N); V=nullbasis(R,act,m); k=len(V)
        if not k: continue
        raw={}
        for l,ee in zip(LAM,E):
            if l==0: continue
            for tt,i,j,D in ee:
                if tt!=t: continue
                if mode and (name(i) in('x','p') or name(j) in('x','p')): continue
                if mode==1 and 'n' in(i,j): continue
                c=coef(D,mode,n,N,cos2); key=(pos[i],pos[j]); raw[key]=raw.get(key,arb(0))+l*B(c)
        A=[[arb(0)]*m for _ in range(m)]
        for (i,j),c in raw.items():
            for p,s in G:
                a,b=p[i],p[j]; w=c*(s[i]*s[j] if mode==1 else 1)/(2*len(G)); A[a][b]+=w; A[b][a]+=w
        Vb=[[B(x) for x in v] for v in V]; W=[[sum((A[a][b]*v[jb] for jb,b in enumerate(act)),arb(0)) for a in act] for v in Vb]
        H=[[sum((x*y for x,y in zip(W[i],Vb[j])),arb(0)) for j in range(k)] for i in range(k)]
        piv=[]                     # interval Cholesky (LDL^T)
        for c in range(k):
            p=H[c][c]; assert p>0,('not PD',t,mode,c,p); piv.append(float(p))
            for i in range(c+1,k):
                f=H[i][c]/p
                for j in range(c,k): H[i][j]-=f*H[c][j]
        nb+=1; worst=min(worst,(min(piv),t,mode)) if worst else (min(piv),t,mode)
print('(2) %d blocks positive definite in ball arithmetic; smallest pivot %.4g (base angle %g deg, mode %d)'%(nb,worst[0],90*worst[1]/N,worst[2]))
print('CERTIFICATE VERIFIED: no exact four-point kernel in R^%d, hence (dimension lemma) in no R^d with d >= %d'%(d,d))
