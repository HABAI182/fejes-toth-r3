# INDEPENDENT CONTROL: finite three-point SDP with no forced identities. Radial nodes = {0} u S u {90}, S closed under a->90-a. minimise c: sum_cyc K <= 3c - perimeter on ALL triples incl. coplanar and pole ones.
import numpy as np, sys, time, clarabel, scipy.sparse as sp
from itertools import combinations_with_replacement as cwr
from m import geg
pi=np.pi
def free(d,S,M,verbose=True,expo=1.0):
    S={round(x,9) for s in S for x in (s,90-s)}|{0.,90.};N=np.array(sorted(S));n=len(N);ix={x:i for i,x in enumerate(N)}
    blocks=[];pos={};nv=0;sq=2**.5
    for m in list(range(M+1))+['e','o']:   # 'e','o' : m=infinity (nonzero only at Delta=0,pi)
        nod=[i for i in range(n) if not((m!=0 and N[i]==0) or ((m=='o' or (m!='e' and m%2)) and N[i]==90))]
        k=len(nod);blocks.append((nv,k));
        for q in range(k):
            for p in range(q+1): pos[m,nod[p],nod[q]]=(nv,1. if p==q else 1/sq);nv+=1
    I,J,Vv=[],[],[];rhs=[];r=0;T=[]
    for t in cwr(N,3):
        c=np.cos(np.radians(t));c=[0. if abs(z)<1e-12 else z for z in c];seen=set()
        for sg in (1,-1):
            if sg<0 and c[0]*c[1]*c[2]==0: continue
            det=1-sum(z*z for z in c)+2*sg*c[0]*c[1]*c[2]
            if det<-1e-10: continue
            row={}
            for (o,i,j) in ((0,1,2),(1,0,2),(2,0,1)):
                a,b=t[i],t[j];ia,ib=ix[a],ix[b]
                if a==0 or b==0: cs=1.
                else: cs=(sg*c[o]-c[i]*c[j])/np.sin(np.radians(a))/np.sin(np.radians(b))
                if det<1e-10: cs=round(cs)*1. if abs(abs(cs)-1)<1e-5 else cs
                cs=min(1.,max(-1.,cs));P=geg(d,M,np.array([cs]))
                lo,hi=min(ia,ib),max(ia,ib)
                for m in range(M+1):
                    if (m,lo,hi) in pos: q,w=pos[m,lo,hi];row[q]=row.get(q,0)+w*P[m][0]
                if abs(cs)==1:
                    for m,val in (('e',1.),('o',cs)):
                        if (m,lo,hi) in pos: q,w=pos[m,lo,hi];row[q]=row.get(q,0)+w*val
            for q,v in row.items(): I.append(r);J.append(q);Vv.append(v)
            I.append(r);J.append(nv);Vv.append(-1.);rhs.append(-sum((np.radians(x)/(pi/2))**expo*(pi/2) for x in t));T.append((*t,sg));r+=1
    A=sp.csc_matrix((Vv,(I,J)),shape=(r,nv+1));A=sp.vstack([A,sp.hstack([-sp.eye(nv),sp.csc_matrix((nv,1))])]).tocsc()
    q=np.zeros(nv+1);q[-1]=1;st=clarabel.DefaultSettings();st.verbose=False;st.max_threads=1
    st.tol_gap_abs=st.tol_gap_rel=st.tol_feas=1e-9
    t0=time.time();sol=clarabel.DefaultSolver(sp.csc_matrix((nv+1,nv+1)),q,A,np.r_[rhs,np.zeros(nv)],[clarabel.NonnegativeConeT(r)]+[clarabel.PSDTriangleConeT(k) for _,k in blocks],st).solve()
    c=sol.x[-1]/3;C=pi*(d-1)/2/d
    if verbose: print('d',d,'nodes',n,'M',M,'triples',r,'nv',nv,sol.status,'three-point bound - target = %.3e'%(c-C),'%.0fs'%(time.time()-t0),flush=True)
    return c-C,sol,T
if __name__=="__main__":
    d,M=int(sys.argv[1]),int(sys.argv[2]);S=[float(x) for x in sys.argv[3].split(',')];free(d,S,M,expo=float(sys.argv[4]) if len(sys.argv)>4 else 1.)
