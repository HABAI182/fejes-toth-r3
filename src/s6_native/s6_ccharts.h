// s6_ccharts.h (s3_charts.h with centred slopes, multiplier terms LAG, sine-law slopes in the exterior) : kernel table access and the 14 shell charts + exterior, everything in cells (h=pi/8), everything integer.
// Common scale of all charts:  6000 F/h / (normaliser in cells);  k8 = 8*6000 K/(8 h)... precisely K = h k8/6000 with k8 = 8V +- 2(b1 C + b2 R), an integer polynomial in cell coordinates.
#pragma once
#include "s6_fix.h"
#include "../../workspace/s1_run/orig/table.h"
// ---- chart constants, all dyadic (cells; S0 is a slope)
#define DY(n,k) (((i64)(n))<<(B-(k)))
static i64 A0=DY(13,4),AC=DY(13,5),A7=DY(3,3),W0=DY(3,1),W1=DY(31,5),R0=DY(1,3),S0=DY(9,6),Q0=DY(11,5),XF=DY(1,1),AL=DY(3,0),BLO=DY(21,3),
 ALO=DY(17,6),AMX=DY(27,6),TAU=DY(13,5); // the last three are consequences of the others (inequalities checked by the verifier, check_constants)
struct Ce{int a,b;};
// cells met by v.  Box passes: open cells.  Centre pass with ridge modes: closed cells, because the smooth part S of mode H is only continuous inside the cell of the box, and a centre on a border must be evaluated in that cell too
static Ce cells(J v,int n){if(!X.grad&&!X.nv&&X.fl){i64 a=-((-v.l)>>B)-1,b=v.h>>B;a=std::min<i64>(n-1,std::max<i64>(0,a));b=std::min<i64>(n-1,b);return Ce{(int)a,(int)std::max(a,b)};}int a=v.l<0?0:(int)std::min<i64>(n-1,v.l>>B);int b=v.h>=n*ONE?n-1:(int)(-((-v.h)>>B))-1;if(b<a)b=a;return Ce{a,b};}
static T loc(const T&v,int j,int n){return capT(v,j*ONE,j==n-1?LIM:(j+1)*ONE)-(i64)j;}
static thread_local i64 LAMK=0;static thread_local int LAMS=0;static thread_local i64 GLO=0,GHI=0; // multiplier, which constraint, range of the constraint (for the search)
static T LAG(const T&F,const T&g,int sel=0){if(X.grad&&LAMS==sel){GLO=g.s.l;GHI=g.s.h;}return LAMK&&LAMS==sel?F-kT(LAMK,g):F;}
#define SKIP {if(X.chk){X.skip=true;return C(0);}}
#define SK(c) if(c)SKIP
#define BAD {X.bad=true;return C(0);}
#define DONE if(X.chk)return C(0);   /* all coverage tests of the chart are behind us */
// ---- ridge handling.  b1=min(U,S)-US , b2=min(U,1-S)-U(1-S).  2 b1=be1.(1,u,v,uv)+q1 , 2 b2=be2.(1,u,v,uv)+q2.
// site modes: decided (one branch on the whole box) | hull of slopes | noise bit: H (linear mean + noise, legal only if the box meets one cell pair) or Z (whole b_i is noise; b_i vanishes on all cell borders)
struct Cb{T u,v,uv,q1,q2;bool h1,h2,norm;i64 e1[4],e2[4];int i,j;};
static inline J mn2(J a,J b){return J{std::min(a.l,b.l),std::min(a.h,b.h)};}
static bool nbit(int id){return X.fl>>id&1;}
// returns mode 0:A (p<=0) 1:B (p>=0) 2:H 3:U 4:Z 5:naive interval
static int mode(int id,J p,bool finite,bool single){if(nbit(id)){if(finite&&!(X.fz>>id&1)){if(!single&&X.grad)X.bad=true;return 2;}return 4;}
 if(p.h<=0)return 0;if(p.l>=0)return 1;if(X.nv)return 5;X.und|=1u<<id;return 3;}
static T noiseT(J n){T r=cst(Z0);r.n=n;r.hn=true;return r;}
static J hullz(J g){return J{std::min(g.l,0ll),std::max(g.h,0ll)};}
static T min0(const T&p){T r=p;if(r.s.h>0)r.s.h=0;if(r.z.h>0)r.z.h=0;if(r.z.l>0)r.z.l=0;GM(p)r.g[i]=hullz(p.g[i]);return r;}
static T max0(const T&p){if(p.s.l>=0)return p;if(p.s.h<=0)return cst(Z0);T r=p;r.s.l=0;if(r.z.l<0)r.z.l=0;if(r.z.h<0)r.z.h=0;GM(p)r.g[i]=hullz(p.g[i]);return r;}
static void setlin(i64*e,bool mu,bool mv,i64 c,i64 cU,i64 cS,i64 cUS){ // c+cU U+cS S+cUS US in the coordinates (1,u,v,uv); U=1-u if mu, S=1-v if mv
 i64 a=mu,b=mu?-1:1,g=mv,d=mv?-1:1;e[0]=c+cU*a+cS*g+cUS*a*g;e[1]=cU*b+cUS*b*g;e[2]=cS*d+cUS*a*d;e[3]=cUS*b*d;}
static Cb cellB(const T&u,const T&v,int i,int j,int id,bool single){Cb c;c.i=i;c.j=j;c.norm=false;c.u=u;c.v=v;c.uv=u*v;c.h1=c.h2=false;bool mu=i>1,mv=j>1;T U=mu?1-u:u,S=mv?1-v:v;
 T p=U-S,q=(1-U)-S;int m=mode(id,p.s,true,single);
 if(m==0)setlin(c.e1,mu,mv,0,2,0,-2);else if(m==1||m==3)setlin(c.e1,mu,mv,0,0,2,-2);else if(m==2)setlin(c.e1,mu,mv,0,1,1,-2);else setlin(c.e1,mu,mv,0,0,0,0);
 if(m==3){c.h1=true;c.q1=kT(2,min0(p));}else if(m==2){c.h1=true;c.q1=noiseT(J{-mag(p.s),0});}
 else if(m>=4){c.h1=true;J U1=I_(1)-U.s,S1=I_(1)-S.s,z=kI(2,mn2(U.s*S1,S.s*U1));c.q1=m==4?noiseT(z):cst(z);}
 m=mode(id+1,q.s,true,single);
 if(m==0)setlin(c.e2,mu,mv,2,-2,-2,2);else if(m==1||m==3)setlin(c.e2,mu,mv,0,0,0,2);else if(m==2)setlin(c.e2,mu,mv,1,-1,-1,2);else setlin(c.e2,mu,mv,0,0,0,0);
 if(m==3){c.h2=true;c.q2=kT(2,min0(q));}else if(m==2){c.h2=true;c.q2=noiseT(J{-mag(q.s),0});}
 else if(m>=4){c.h2=true;J U1=I_(1)-U.s,S1=I_(1)-S.s,z=kI(2,mn2(U.s*S.s,S1*U1));c.q2=m==4?noiseT(z):cst(z);}
 return c;}
// everything divided by v (cell j=0, S=v): coordinates (.,.,1,u). rm = (4-b)/v for i=3 ; for i=0 the side is known to satisfy b>=c, i.e. U/v>=1
static Cb cellN(const T&u,const T&v,int i,const R*rm,int id){Cb c;c.i=i;c.j=0;c.norm=true;c.u=u;c.h1=c.h2=false;bool mu=i>1;T U=mu?1-u:u;for(int k=0;k<4;k++)c.e1[k]=c.e2[k]=0;
 auto lin=[&](i64*e,i64 k,i64 kU){e[2]=k+(mu?kU:0);e[3]=mu?-kU:kU;};
 if(i==0)lin(c.e1,2,-2);else{R r=i==3&&rm?*rm:rdiv(U,v);J p=J{r.t.s.l-ONE,r.inf?LIM:r.t.s.h-ONE};int m=mode(id,p,false,false);
  if(m==3&&r.inf){X.bad=true;m=4;}
  if(m==0){lin(c.e1,0,-2);c.h1=true;c.q1=kT(2,r.t);}else if(m==1)lin(c.e1,2,-2);else if(m==3){lin(c.e1,2,-2);c.h1=true;c.q1=kT(2,min0(r.t-1));}
  else{J U1=I_(1)-U.s,v1=I_(1)-v.s,z;z.l=std::min(mf(std::max(0ll,r.t.s.l),std::max(0ll,v1.l)),U1.l);z.h=r.inf?U1.h:std::min(mc(std::max(0ll,r.t.s.h),std::max(0ll,v1.h)),U1.h);z=kI(2,z);c.h1=true;c.q1=m==4?noiseT(z):cst(z);}}
 {T U1=1-U;R r=rdiv(U1,v);J p=J{r.t.s.l-ONE,r.inf?LIM:r.t.s.h-ONE};int m=mode(id+1,p,false,false);if(m==3&&r.inf){X.bad=true;m=4;}
  if(m==0){lin(c.e2,-2,2);c.h2=true;c.q2=kT(2,r.t);}else if(m==1)lin(c.e2,0,2);else if(m==3){lin(c.e2,0,2);c.h2=true;c.q2=kT(2,min0(r.t-1));}
  else{J v1=I_(1)-v.s,z;z.l=std::min(mf(std::max(0ll,r.t.s.l),std::max(0ll,v1.l)),U.s.l);z.h=r.inf?U.s.h:std::min(mc(std::max(0ll,r.t.s.h),std::max(0ll,v1.h)),U.s.h);z=kI(2,z);c.h2=true;c.q2=m==4?noiseT(z):cst(z);}}
 return c;}
struct Co{i64 a[4],c1,c2;};
static Co operator-(const Co&p,const Co&q){Co r;for(int k=0;k<4;k++)r.a[k]=p.a[k]-q.a[k];r.c1=p.c1-q.c1;r.c2=p.c2-q.c2;return r;}
static Co axpy(const Co&p,i64 m,const Co&q){Co r;for(int k=0;k<4;k++)r.a[k]=p.a[k]+m*q.a[k];r.c1=p.c1+m*q.c1;r.c2=p.c2+m*q.c2;return r;}
static Co node(const Cb&c,int n){int i=c.i,j=c.j,I=i>1?3-i:i,S=j>1?3-j:j;bool x=(i>1)!=(j>1);i64 cc=x?-CT[I*2+S][8-n]:CT[I*2+S][n],cr=x?-RT[I*2+S][8-n]:RT[I*2+S][n];
 i64 a=VT[i*5+j][n],b=VT[i*5+j+1][n],d=VT[i*5+5+j][n],e=VT[i*5+6+j][n];Co r;i64 V[4]={8*a,8*(d-a),8*(b-a),8*(e-d-b+a)};for(int k=0;k<4;k++)r.a[k]=V[k]+cc*c.e1[k]+cr*c.e2[k];r.c1=cc;r.c2=cr;return r;}
static T dot(const Co&k,const Cb&c){if(c.norm)return k.a[3]?kT(k.a[3],c.u)+k.a[2]:C(k.a[2]);return kT(k.a[1],c.u)+kT(k.a[2],c.v)+kT(k.a[3],c.uv)+k.a[0];} // the part linear in (1,u,v,uv)
// coefficient (c0 + c1 z) times a ridge term q ; the coefficient is formed first, so that noise is not counted twice
static T rterm(i64 c0,i64 c1,const T&z,const T&q){if(q.hn){J k=I_(c0)+kI(c1,z.s);return noiseT(k*q.n);}return (kT(c1,z)+c0)*q;}
static T rint_(i64 c0,const T&q){return kT(c0,q);}
// average of the k8-slope over [0,A]: [k8(node e0)-k8(e0+dir A)]/A, optionally divided by the side c.   rm=(4-b)/c for b in the last cell
static T avgC(const Cb&cb,const T&A,int e0,int dir,int nmax){Ce cA=cells(A.s,nmax);T out;bool f=true;Co K0=node(cb,e0);
 for(int n=cA.a;n<=cA.b;n++){Co P=K0-node(cb,e0+dir*n),Q=K0-node(cb,e0+dir*(n+1)),D=Q-P;T r=dot(D,cb);
  if(n>0){Co M=axpy(P,-n,D);T iA=C(1)/capT(A,n*ONE,n==nmax-1?LIM:(n+1)*ONE);r=r+dot(M,cb)*iA;if(cb.h1)r=r+rterm(D.c1,M.c1,iA,cb.q1);if(cb.h2)r=r+rterm(D.c2,M.c2,iA,cb.q2);}
  else{if(cb.h1)r=r+rint_(D.c1,cb.q1);if(cb.h2)r=r+rint_(D.c2,cb.q2);}
  out=f?r:hu(out,r);f=false;}return out;}

// a kernel site met by several cells: the old rule (slopes for every pair of points) in local variables, then the chain rule ; the centre value is a separate evaluation at the centre
template<class Fn> static T site(bool one,int m,const T*const*in,const R*rq,Fn f){if(!X.ctr||one)return f(in,rq);T L[4],P[4];const T*pl[4],*pp[4];R rl,rp;int k=m+(rq?1:0);
 for(int j=0;j<k;j++){const T&a=j<m?*in[j]:rq->t;L[j]=cst(a.s);if(a.gm){L[j].g[j]=pt(ONE);L[j].gm=(unsigned char)(1<<j);}P[j]=cst(a.z);pl[j]=&L[j];pp[j]=&P[j];}
 if(rq){rl=*rq;rl.t=L[m];rp.t=cst(rq->inf?rq->zc:rq->t.z);rp.inf=rq->inf&&rq->zinf;if(rp.inf)rp.t=cst(rq->t.s);rp.zc=rp.t.s;rp.zinf=rp.inf;}
 X.ctr=false;T r=f(pl,rq?&rl:0);unsigned u=X.und,c=X.con;X.grad=false;T v=f(pp,rq?&rp:0);X.grad=true;X.ctr=true;X.und=u;X.con=c;
 T o=cst(r.s);o.z=v.s;o.n=r.n;o.hn=r.hn;for(int j=0;j<k;j++)if(r.gm>>j&1){const T&a=j<m?*in[j]:rq->t;for(int i=0;i<4;i++)if(a.gm>>i&1){J t=r.g[j]*a.g[i];o.g[i]=o.gm>>i&1?o.g[i]+t:t;o.gm|=1<<i;}}if(!o.gm)o.z=o.s;return o;}
static bool one(J v,int n){Ce c=cells(v,n);return c.a==c.b;}
// linear interpolation of k8 in the angle over all angle cells met
static T interp(const Cb&cb,const T&D){Ce cD=cells(D.s,8);T out;bool f=true;for(int k=cD.a;k<=cD.b;k++){T w=loc(D,k,8);Co P=node(cb,k),Q=node(cb,k+1);Co D=Q-P;T r=dot(P,cb)+w*dot(D,cb);if(cb.h1)r=r+rterm(P.c1,D.c1,w,cb.q1);if(cb.h2)r=r+rterm(P.c2,D.c2,w,cb.q2);out=f?r:hu(out,r);f=false;}return out;}
static T Xav0(const T&b,const T&c,const T&A,int end,bool norm,int id,const R*rm){Ce ci=cells(b.s,4),cj=cells(c.s,4);bool sg=ci.a==ci.b&&cj.a==cj.b;T out;bool f=true;
 for(int i=ci.a;i<=ci.b;i++)for(int j=cj.a;j<=cj.b;j++){T u=loc(b,i,4),v=loc(c,j,4);T r;if(norm&&j==0)r=avgC(cellN(u,v,i,rm,id),A,end?8:0,end?-1:1,8);else{r=avgC(cellB(u,v,i,j,id,sg&&!norm),A,end?8:0,end?-1:1,8);if(norm)r=r/c;}out=f?r:hu(out,r);f=false;}return out;}
static T Xav(const T&b,const T&c,const T&A,int end,bool norm,int id,const R*rm=0){const T*in[3]={&b,&c,&A};return site(one(b.s,4)&&one(c.s,4)&&one(A.s,8),3,in,rm,[&](const T*const*x,const R*q){return Xav0(*x[0],*x[1],*x[2],end,norm,id,q);});}
// [k8(c,a,B)-k8(c,0)]/a, a in cell 0 ; rq=(4-c)/a
static T Dq0(const T&a,const T&c,const T&D,const R*rq,int id){Ce cc=cells(c.s,4);T out;bool f=true;for(int j=cc.a;j<=cc.b;j++){T r=interp(cellN(loc(c,j,4),a,j,rq,id),D);out=f?r:hu(out,r);f=false;}return out;}
static T Dq(const T&a,const T&c,const T&D,const R*rq,int id){const T*in[3]={&a,&c,&D};return site(one(c.s,4)&&one(D.s,8),3,in,rq,[&](const T*const*x,const R*q){return Dq0(*x[0],*x[1],*x[2],q,id);});}
static T K80(const T&a,const T&b,const T&D,int id){Ce ca=cells(a.s,4),cb=cells(b.s,4);bool sg=ca.a==ca.b&&cb.a==cb.b;T out;bool f=true;for(int i=ca.a;i<=ca.b;i++)for(int j=cb.a;j<=cb.b;j++){T r=interp(cellB(loc(a,i,4),loc(b,j,4),i,j,id,sg),D);out=f?r:hu(out,r);f=false;}return out;}
static T K8(const T&a,const T&b,const T&D,int id){const T*in[3]={&a,&b,&D};return site(one(a.s,4)&&one(b.s,4)&&one(D.s,8),3,in,0,[&](const T*const*x,const R*){return K80(*x[0],*x[1],*x[2],id);});}
// ---- mean slope of tau (in units 0.128) between l and h.  At l=h on a node of tau the quotient has no value of its own, so a constant slope is never decided at a point:
// site modes (fl,fz): (0,1) constant +1, (1,1) constant -1 (both verified on the box, then used as they are at the centre) ; (1,0) noise ; (0,0) difference quotient, needs h>l
static const int TG[8]={-1,1,1,-1,1,-1,-1,1},TA[8]={0,-2,-2,4,-4,6,6,-8};
static T tauP(const T&x){Ce c=cells(x.s,8);T out;bool f=true;for(int k=c.a;k<=c.b;k++){T y=capT(x,k==0?-LIM:k*ONE,k==7?LIM:(k+1)*ONE);T r=(TG[k]>0?y:-y)+(i64)TA[k];out=f?r:hu(out,r);f=false;}return out;}
static T tsl(const T&l,const T&h,int id){J v=J{std::max(0ll,std::min(l.s.l,h.s.l)),std::max(0ll,std::max(l.s.h,h.s.h))};Ce c=cells(v,8);int a=9,b=-9;for(int k=c.a;k<=c.b;k++){a=std::min(a,TG[k]);b=std::max(b,TG[k]);}J m=J{a*ONE,b*ONE};
 if(X.nv){if(a==b)return cst(m);}else{bool f=nbit(id),z=X.fz>>id&1;if(z){i64 k=f?-1:1;if(X.grad&&!(a==k&&b==k))X.bad=true;return C(k);}if(f)return noiseT(m);if(X.grad&&a==b)X.con|=(a>0?1u<<16:1u<<16|1u)<<id;}if(X.nv&&(h-l).s.l<=0)return cst(m);X.und|=1u<<id;const T*in[2]={&l,&h};return site(false,2,in,0,[&](const T*const*x,const R*)->T{const T&l=*x[0],&h=*x[1];T df=h-l;if(df.s.l<=0)BAD T q=(tauP(h)-tauP(l))/df;q.s.l=std::max(q.s.l,m.l);q.s.h=std::min(q.s.h,m.h);if(q.s.l>q.s.h)q.s=m;q.z=q.s;return q;});}
// ==== charts.  sa=SNC(a)=sin(h a)/a, VRC(a)=(1-cos h a)/a^2, ATQ(y)=atan(y)/(h y): all angles come out in cells
static const R NOR={};
// type +, obtuse vertex between a=t b<=b, angle 8-w.  6000 F/h/(a w)
static T flatP(const T&a,const T&t,const T&b,const T&w,const R&mq,bool clamp){T sa=fn(SNC,a),sb=fn(SNC,b),ca=fn(COS,a),cb=fn(COS,b),cw=fn(COS,w),sw=fn(SNC,w),ts=t*sa,tc=ts*cb;
 T d1=ca*sb+tc*cw,p1=ts*(w*sw),d2=tc+(sb*ca)*cw;if(d1.s.l<=0||d2.s.l<=0)BAD T sc=sqrtT(sq(p1)+sq(d1)); // sin(c)/b
 T q=(sa*sb)*(w*fn(VRC,w))/((1+t)*fn(SNC,b*(1+t))+sc),aw=a*w,E=kT(2,q*fe(ATQ,aw*q));       // tan(e/2)=a w q ; e=a+b-c=a w E
 T rcm=1-E*w,c=b+a*rcm;SK(c.s.l>4*ONE) R mm=radd(mq,-rcm);SK(!mm.inf&&mm.t.s.h<0) SK(a.s.h<=A0&&w.s.l>=W1) DONE R g0=mm;if(LAMK&&g0.inf)BAD if(clamp){if(!mm.inf)mm.t=max0(mm.t);c=4-max0(4-c);} // c<=4 on legal points; charts 11, 12 have finite (4-c)/a or v>0
 T y1=p1/d1,q1=fe(ATQ,y1),A=y1*q1,Aq=q1*(sa*sw)/d1,y2=sb*(w*sw)/d2,q2=fe(ATQ,y2),Bw=q2*(sb*sw)/d2;
 T r=Xav(c,b,A,0,true,0)*Aq+Xav(c,a,Bw*w,0,true,2,&mm)*Bw+Xav(b,a,w,1,true,4,&mq);
 T e=aw*E;T m=tsl(a-e,a,6)+tsl(b-e,b,7)-tsl(c,c+e,8);r=r+E*(kT(768,m)-6000);
 i64 nm=ONE-mq.t.s.l;if(nm>0){if(!X.nv&&!mq.inf&&w.s.l>0)r=r-kT(12000,max0(1-mq.t)/w);else if(!X.nv)r=r-kT(12000,E);else{i64 hi=std::max(0ll,E.s.h),top=hi;if(w.s.l>0)top=std::min(hi,dc(nm,w.s.l));r=r+noiseT(J{mi(-12000,top),0});}}   // -2 (a+b-4)^+/(a w) , 0<=.<=E
 if(g0.inf)return r;return LAG(r,g0.t);}
static T R1(const T*x){T a=x[0]*x[1];return flatP(a,x[0],x[1],x[2],rdiv(4-x[1],a),false);}      // t,b,w
static T R11(const T*x){T b=4-x[1]*x[0];return flatP(x[0],x[0]/b,b,x[2],fin(x[1]),true);}      // a,m,w
static T R12(const T*x){T a=x[0]*x[1],b=4-x[1];return flatP(a,a/b,b,x[2],rdiv(C(1),x[0]),true);} // v,q,w
// type -, vertex between a and c=4-m a with angle 8-w.  6000 F/h/(a w)
static T R2(const T*x){T a=x[0],m=x[1],w=x[2],ma=m*a,c=4-ma;T sa=fn(SNC,a),sna=fn(SIN,a),ca=fn(COS,a),sc=fn(COS,ma),cc=fn(SIN,ma),cw=fn(COS,w),sw=fn(SNC,w),sinw=w*sw;
 SK(c.s.h<a.s.l) SK(a.s.h<=A0&&w.s.l>=W1) T d1=ca*sc+(sna*cc)*cw,p1=sna*sinw,d2=cc*sna+(sc*ca)*cw;if(d1.s.l<=0||d2.s.l<=0)BAD T sb=sqrtT(sq(p1)+sq(d1));
 T q=(sa*sc)*(w*fn(VRC,w))/(fn(COS,a*(1-m))+sb),aw=a*w,E=kT(2,q*fe(ATQ,aw*q)),mb=1-m-E*w;SK(mb.s.h<0) T b=4-a*mb;SK(b.s.h<a.s.l) DONE
 T y1=p1/d1,q1=fe(ATQ,y1),A=y1*q1,Aq=q1*(sa*sw)/d1,y2=sc*sinw/d2,q2=fe(ATQ,y2),Cw=q2*(sc*sw)/d2;R rm=fin(m),rb=fin(mb);
 T r=Xav(b,c,A,1,false,0)*Aq+Xav(c,a,w,1,true,2,&rm)+Xav(b,a,Cw*w,1,true,4,&rb)*Cw;T e=aw*E;
 return LAG(r+E*(kT(768,tsl(a-e,a,6)+tsl(b-e,b,7)+tsl(c-e,c,8))-18000),mb);}
static bool other(const T&s1,const T&q,const T&a){return (s1.s.h<=S0&&q.s.h<=Q0&&a.s.h<=AC)||(a.s.l>=A7&&q.s.h<=R0);} // covered by chart 5 / chart 7
// type +, small a, angle D between a=t c and c<=b.  6000 F/h/a ; s1=(b-c)/a
static T smallP(const T&a,const T&t,const T&c,const T&D,const R&rq,const T&qc){T sa=fn(SNC,a),sc=fn(SNC,c),ca=fn(COS,a),cc=fn(COS,c),cB=fn(COS,D),sB=fn(SIN,D),sab=sa*cB,tc=t*cc;
 T Px=sc*sB,Cx=tc*sa-(sc*ca)*cB,sb=sqrtT(sq(Px)+sq(Cx));T y=(tc*fn(VRC,a)-sab*sc)/(sb+sc);T s1=kT(2,y*fe(ATQ,a*y));SK(s1.s.h<0)
 T b=c+a*s1;SK(b.s.l>4*ONE) R rr=radd(rq,-s1);SK(!rr.inf&&rr.t.s.h<0) SK(other(s1,qc,a)) DONE T d=ca*sc-tc*sab;if(d.s.l<=0)BAD R g0=rr;if(LAMK&&g0.inf)BAD if(!rr.inf)rr.t=max0(rr.t);b=4-max0(4-b); // legal points have b<=4
 T sd=sa*sB/d,y1=t*sd,q1=fe(ATQ,y1),Ac=q1*sd,A=y1*q1,Cn=ang2T(Px,Cx);
 T F=kT(6768,s1)-6000+Xav(b,c,A,0,true,0)*Ac-Dq(a,c,D,&rq,2)-Dq(a,b,Cn,&rr,4);if(g0.inf)return F;return LAG(F,g0.t);}
static T R3(const T*x){T a=x[0]*x[1],q=4-x[1];SK(a.s.l>A0) return smallP(a,x[0],x[1],x[2],rdiv(q,a),q);}            // t,c,D
static T R13(const T*x){T q=x[1]*x[0],c=4-q;return smallP(x[0],x[0]/c,c,x[2],fin(x[1]),q);}                      // a,m,D
static T R14(const T*x){T a=x[0]*x[1],c=4-x[1];SK(a.s.l>A0) return smallP(a,a/c,c,x[2],rdiv(C(1),x[0]),x[1]);}   // v,q,D
// type -, small a, c=4-m a, angle D.  6000 F/h/a
static T R4(const T*x){T a=x[0],m=x[1],D=x[2],ma=m*a,c=4-ma;T sa=fn(SNC,a),sna=a*sa,ca=fn(COS,a),sc=fn(COS,ma),cc=fn(SIN,ma),cB=fn(COS,D),sB=fn(SIN,D),scc=sc*ca;
 T Px=sc*sB,Cx=cc*sna-scc*cB,sb=sqrtT(sq(Px)+sq(Cx)),y=(cc*(a*fn(VRC,a))-(sa*sc)*cB)/(sb+sc),dl=kT(2,y*fe(ATQ,a*y)),rr=dl-m;SK(rr.s.h<0) T ar=a*rr,b=4-ar;
 SK((dl.s.h<=S0&&a.s.h<=AC)||(a.s.l>=A7&&ma.s.h<=R0&&ar.s.h<=R0)) DONE T d=scc-(sna*cc)*cB;if(d.s.l<=0)BAD T sd=sa*sB/d,y1=a*sd,q1=fe(ATQ,y1),Aa=q1*sd,A=y1*q1,Cn=8-ang2T(Px,Cx);
 R rm=fin(m),r2=fin(rr);
 return LAG(kT(6768,dl)-6000+Xav(b,c,A,1,false,0)*Aa-Dq(a,c,D,&rm,2)-Dq(a,b,Cn,&r2,4),rr);}
// apex, both sides near 4: b=4-r, c=4-r z, angle A.  6000 F/h/r
static T avgD0(const T&b,const T&c,const T&s,const T&r0,int id){Ce ci=cells(b.s,4),cj=cells(c.s,4);bool sg=ci.a==ci.b&&cj.a==cj.b;T dv=r0*s,out;bool f=true; // [k8(b,c,4+r s)-k8(b,c,4)]/r
 for(int i=ci.a;i<=ci.b;i++)for(int j=cj.a;j<=cj.b;j++){Cb cb=cellB(loc(b,i,4),loc(c,j,4),i,j,id,sg);
  if(s.s.h>=0){T q=-(capT(s,0,LIM)*avgC(cb,capT(dv,0,LIM),4,1,4));out=f?q:hu(out,q);f=false;}
  if(s.s.l<0){T q=capT(s,-LIM,0)*avgC(cb,-capT(dv,-LIM,0),4,-1,4);out=f?q:hu(out,q);f=false;}}return out;}
static T avgD(const T&b,const T&c,const T&s,const T&r0,int id){const T*in[4]={&b,&c,&s,&r0};return site(one(b.s,4)&&one(c.s,4)&&(s.s.l>=0||s.s.h<0)&&mag((r0*s).s)<=ONE,4,in,0,[&](const T*const*x,const R*){return avgD0(*x[0],*x[1],*x[2],*x[3],id);});}
static T node900(const T&r,const T*rh,const T&a,int id){ // [k8(4-r rh,a,4)-k8(4,a,4)]/r ; rh=0 means rh=1
 T U=rh?r* *rh:r,out;bool f=true;Ce ca=cells(a.s,4);T u=1-U;for(int j=ca.a;j<=ca.b;j++){T v=loc(a,j,4);bool mv=j>1;T S=mv?1-v:v,hS=rh?*rh*S:S,h1=rh?*rh-hS:1-S; // h1=rh(1-S)
  // b1/r=min(rh(1-S),S(1-U)/r), b2/r=min(rh S,(1-S)(1-U)/r)
  auto mnr=[&](const T&p,const T&k,int id2){R q=rdiv(k*u,r);J pq=J{p.s.l-(q.inf?LIM:q.t.s.h),p.s.h-q.t.s.l};int m=mode(id2,pq,false,false);if(m==3&&q.inf){X.bad=true;m=4;}if(m==0)return p;if(m==1)return q.t;if(m==3)return p+min0(q.t-p);
   J z=J{std::min(p.s.l,q.t.s.l),q.inf?p.s.h:std::min(p.s.h,q.t.s.h)};return m==4?noiseT(z):cst(z);};
  T b1=mnr(h1,S,id),b2=mnr(hS,1-S,id+1);int I=mv?3-j:j;i64 g=mv?1:-1; // both folded: +, only the first: -
  i64 dV0=8*(VT[15+j][4]-VT[20+j][4]),dV1=8*(VT[16+j][4]-VT[21+j][4])-dV0;T V=kT(dV1,v)+dV0;if(rh)V=*rh*V;T q=V+kT(2*g*CT[I][4],b1)+kT(2*g*RT[I][4],b2);out=f?q:hu(out,q);f=false;}return out;}
static T node90(const T&r,const T*rh,const T&a,int id){const T*in[3]={&r,&a,rh};return site(one(a.s,4),rh?3:2,in,0,[&](const T*const*x,const R*){return node900(*x[0],rh?x[2]:0,*x[1],id);});}
static T R7(const T*x){T r=x[0],z=x[1],A=x[2],Q=z*r;bool low=(X.nv||X.grad)?A.s.h<=4*ONE:!(X.fz>>9&1);if(X.grad&&low==(bool)(X.fz>>9&1))X.con|=1u<<25;if(X.nv||X.grad){if(!low&&A.s.l<4*ONE)BAD if(X.grad&&low==(bool)(X.fz>>9&1))BAD} // side of 4: fz bit 9, verified on the box
 T cr=fn(COS,r),cq=fn(COS,Q),cA=fn(COS,A),sA=fn(SIN,A),scr=fn(SNC,r),scq=z*fn(SNC,Q);T n0=scq*cr-(scr*cq)*cA,n1=scr*cq-(scq*cr)*cA,qs=cq*sA,rs=cr*sA;
 T sav=sqrtT(sq(qs)+sq(r*n0)),N=cA*(fn(VRC,r)+cr*(sq(z)*fn(VRC,Q)))-scr*scq,y=r*N/(sav+sA),dq=kT(2,y*fe(ATQ,r*y)),dc=r*dq;
 T tA=low?A:8-A,dth=low?-dq:dq,a=tA-r*dth;SK(a.s.l>=4*ONE-XF) SK(a.s.h<=A7) SK(a.s.l>4*ONE) DONE
 T F=kT(6000,1+z+dth)+kT(1536,dth*tsl(tA,a,8));
 {const T*in[3]={&A,&z,&r};F=F-site(one(A.s,8),3,in,0,[&](const T*const*x,const R*){const T&A=*x[0],&z=*x[1],&r=*x[2];Ce cE=cells(A.s,8);T out;bool f=true;T zr=z*r,z1=1+z;for(int k=cE.a;k<=cE.b;k++){T w=loc(A,k,8); // [k8(4-r,4-z r,A)-k8(4,4,A)]/r ; b1=z r(1-r), b2=z r^2
   auto li=[&](int n){i64 a=VT[24][n],b=VT[19][n],e=VT[18][n],cc=CT[0][n],rr=RT[0][n];return kT(8*(b-a),z1)+kT(2*cc,z)+kT(8*(e-2*b+a)-2*cc+2*rr,zr);};
   T p=li(k),q=li(k+1),e=p+w*(q-p);out=f?e:hu(out,e);f=false;}return out;});}
 for(int side=0;side<2;side++){T q=side==0?n0/qs:n1/rs,bq=q*fe(ATQ,r*q),s=low?-bq:bq;F=F-avgD(side==0?4-r:4-Q,a,s,r,side*2)-node90(r,side==0?0:&z,a,4+2*side);}
 return F;}
// frame: X>=Y=X s>=Z. mode 0: type +, all angles <=4, Z=Y t ; 1: type +, last angle >=4, Z=tau X Y ; 2: type -, Z=Y t.   1500 F/h/(X Y)
static T frame(const T*x,int md){T Xx=x[0],s=x[1],t=md==1?x[2]*Xx:x[2];bool pos=md!=2;T Y=Xx*s,Z=Y*t,st=s*t,XY=Xx*Y;
 T P=fn(SNC,Xx),Q=fn(SNC,Y),W=fn(SNC,Z),cP=fn(COS,Xx),cQ=fn(COS,Y),cR=fn(COS,Z),PQ=P*Q;auto sgn=[&](const T&v){return pos?v:-v;};
 if(md==0){T df=t*W-Xx*PQ;SK(df.s.h<0)}if(md==1){T dg=x[2]*W-PQ;SK(dg.s.l>0)}DONE
 T cqr=cQ*cR,cpr=cP*cR,cpq=cP*cQ,WY=W*(st*Y),WX=W*(t*Xx);
 T ux=(P-sgn(Q*WY))/cqr,uy=(Q-sgn(P*WX))/cpr,uy2=(t*W-sgn(Xx*PQ))/cpq,ux2=s*uy2,dx=Xx*ux,dy=Y*uy,dz=Y*uy2;if(mag(dx.s)>=DY(3,3)||mag(dy.s)>=DY(3,3)||mag(dz.s)>=DY(3,3))BAD // sin(pi/8)>3/8
 T Dx=ux*fe(ASQ,dx),Dy=uy*fe(ASQ,dy),nz=fe(ASQ,dz),DY_=uy2*nz,DX=ux2*nz;
 T vP=fn(VRC,Xx),vQ=fn(VRC,Y),vR=fn(VRC,Z);auto two=[&](const T&num,const T&den){T q=num/den;return kT(2,q*fe(ATQ,XY*q));};
 T ex=two((sgn((Q*W)*st)-(P*Y)*(vQ+cQ*(sq(t)*vR)))/cqr,cP+sqrtT(1-sq(dx)));
 T ey=two((sgn((P*W)*t)-(Q*Xx)*(vP+cP*(sq(st)*vR)))/cpr,cQ+sqrtT(1-sq(dy)));T ez;
 if(md==1){DY_=-DY_;DX=-DX;ez=x[2]-(PQ-W*x[2])/cpq*nz;}else ez=two((sgn(PQ)-WX*(vP+cP*(sq(s)*vQ)))/cpq,cR+sqrtT(1-sq(dz)));
 i64 kl=pos?351:48,kz=md==0?351:48,ml=pos?666:-426,mz=md==0?666:-426;
 T r=kT(1116,ex+ey+ez)+kT(280,Dx*(1+t)+Dy*(1+st)+DY_+DX);
 r=r-st*(kT(kl,Dx*Xx)+92)-t*(kT(kl,Dy*Y)+92)-(kT(kz,DY_*Y)+92)-kT(ml,t*Dx+st*Dy)-kT(mz,DX);return r;}
// ==== exterior: 6000 F/h on sorted sides a<=b<=c
static void angs(const J*xs,int sg,J*r,T*A){J S=hf(xs[0]+xs[1]+xs[2]),f;auto cl=[](J v){v.l=std::max(v.l,0ll);v.h=std::max(v.h,0ll);return v;};
 GR{int p=(i+1)%3,q=(i+2)%3;f=tab(sg>0?SIN:COS,cl(hf(xs[p]+xs[q]-xs[i]))).v;r[i]=sqT(cl(f)).v;}r[3]=sqT(cl(tab(SIN,cl(sg>0?S:S-I_(4))).v)).v; // tan^2(A_i/2)=f_p f_q/(f_3 f_i)
 GR{int p=(i+1)%3,q=(i+2)%3;J v=kI(2,ang2J(r[p]*r[q],r[3]*r[i]));if(v.h>8*ONE)v.h=8*ONE;A[i]=cst(v);}}
static T EXT(const T*x,int sg){const J a=x[0].s,b=x[1].s,c=x[2].s;
 if(X.chk){if(a.l>b.h||b.l>c.h)SKIP if(sg>0){if(c.l>a.h+b.h)SKIP}else if(a.h+b.h+c.h<8*ONE)SKIP
  if(a.h<=A0)SKIP if(a.l>=4*ONE-XF)SKIP if(b.l>=4*ONE-R0)SKIP
  J s0=tab(SIN,a).v,s1=tab(SIN,b).v,c0=tab(COS,a).v,c1=tab(COS,b).v,c2=tab(COS,c).v,cw=tab(COS,pt(W0)).v;J g=c0*c1-cw*(s0*s1);
  if(sg>0){if((g-c2).l>=0)SKIP}else if(a.h<=AL){if((g+c2).l>=0)SKIP J s2=tab(SIN,c).v;if((c0*c2-cw*(s0*s2)+c1).l>=0)SKIP}return C(0);}
 const J xs[3]={a,b,c};T A[3];J r[4];angs(xs,sg,r,A);
 // sine law: sin x_p sin x_q sin A_i does not depend on i, hence dA_i/dx_i = +-1/(sin x_p sin A_q) = +-1/(sin x_q sin A_p) and dA_i/dx_p = -+cos A_q/(sin x_p sin A_q)
 if(X.grad){for(int i=0;i<4;i++)if(r[i].l<=0)BAD /* no degenerate triangle in the box */ J is[3],m[3],r2[4];T Am[3];GR is[i]=tab(SIN,xs[i]).v;
  auto sl=[&]()->bool{J sn[3],cs[3];GR{sn[i]=tab(SIN,A[i].s).v;if(sn[i].l<=0)return false;cs[i]=tab(COS,A[i].s).v;}
   GR{int p=(i+1)%3,q=(i+2)%3;J u=I_(1)/(is[p]*sn[q]),w=I_(1)/(is[q]*sn[p]),a=cs[q]*u,b=cs[p]*w;u=J{std::max(u.l,w.l),std::min(u.h,w.h)};if(u.l>u.h)return false;A[i].gm=x[0].gm|x[1].gm|x[2].gm;
    A[i].g[i]=sg>0?u:-u;A[i].g[p]=sg>0?-a:a;A[i].g[q]=sg>0?-b:b;}return true;};
  GR m[i]=X.ctr?x[i].z:pt((xs[i].l+xs[i].h)>>1);angs(m,sg,r2,Am);if(!sl())BAD
  J v[3];GR v[i]=Am[i].s+A[i].g[0]*(xs[0]-m[0])+A[i].g[1]*(xs[1]-m[1])+A[i].g[2]*(xs[2]-m[2]); // A(x) in A(c)+sum g_i (x_i-c_i)
  GR{A[i].s=J{std::max(v[i].l,A[i].s.l),std::min(v[i].h,A[i].s.h)};if(A[i].s.l>A[i].s.h)BAD}if(!sl())BAD GR A[i].z=X.ctr?Am[i].s:A[i].s;}
 T F=kT(-6000,x[0]+x[1]+x[2])+48000;GR{int p=(i+1)%3,q=(i+2)%3;F=F-K8(x[p],x[q],A[i],2*i);}
 if(sg<0&&a.h>AL){if(LAMK)BAD return F;}T k=cst(pt(8*ONE-W0));F=LAG(F,k-A[2],0);if(sg<0)F=LAG(F,k-A[1],1);return F;}
// ==== clusters (one box each): both lower-bound coefficients must be >0
static J fv(int t,J x){return tab(t,x).v;}
static bool clP(i64 a_,i64 q_,i64 s_,i64*out){J a=pt(a_),W=pt(q_),s=pt(s_),h=Hj,ha=pt(a_/2);J ta=fv(SIN,ha)/fv(COS,ha),cq=fv(COS,W),tq=fv(SIN,W)/cq,one=I_(1),k=h/fv(SNC,ha),th=ta/(h*ha),sig=h/fv(SNC,a);
 J xs=s*sig/cq+ta*tq;J nx=fv(ASQ,xs),cn=sqT(one-sqJ(xs)).v,ns=nx*sig/cq,nu=nx*(h*ta)/cq,kap=s*k,lam=sqT(one-sqJ(kap)).v,z=fv(SIN,ha)/cq,rh=h*fv(ASQ,z)*(one/k)/cq,rl=one-th*sqJ(kap)/(one+lam),c3=kI(213,ta)/(cn*cq);
 if(!((a+W).h<ONE&&(ns*s+nu*W).h<ONE&&(rh*a).h<ONE&&W.h<ONE/2))return false;
 J u1=kI(558,th*s*sqJ(k)/(one+lam))+kI(140,a*rh)+kI(280,ns)+kI(140,nu*a)+kI(2,c3*a),u2=kI(133,W*rh)+kI(280,nu)+kI(3,c3);
 out[0]=846*ONE-u1.h;out[1]=hf(kI(67,rl)).l+92*ONE-u2.h;return out[0]>0&&out[1]>0&&!OVF;}
static bool clM(i64 a_,i64 s_,i64*out){J a=pt(a_),s=pt(s_),h=Hj,ha=pt(a_/2),one=I_(1),cq=fv(COS,J{(a*s).h,(a*s).h}),k=h/fv(SNC,ha),th=fv(SIN,ha)/fv(COS,ha)/(h*ha),kap=s*k,lam=sqT(one-sqJ(kap)).v,sig=h/fv(SNC,a),x=s*sig/cq,n=fv(ASQ,x)*sig/cq,z=fv(SIN,ha)/cq,rh=h*fv(ASQ,z)/k/cq;
 if(!((n*s).h<ONE&&(rh*a).h<ONE&&(a+a*s).h<ONE))return false;J u=kI(558,th*s*sqJ(k)/(one+lam))+kI(140,a*rh)+kI(76,sqJ(a)*s*rh)+kI(280,n);out[0]=846*ONE-u.h;return out[0]>0&&!OVF;}
static int REG;static T ev(const T*x){switch(REG){case 1:return R1(x);case 2:return R2(x);case 3:return R3(x);case 4:return R4(x);case 7:return R7(x);case 8:return frame(x,0);case 9:return frame(x,1);case 10:return frame(x,2);case 11:return R11(x);case 12:return R12(x);case 13:return R13(x);case 14:return R14(x);case 15:return EXT(x,1);case 16:return EXT(x,-1);}abort();}
struct Box{J x[3];};
static Box domain(int R){auto D=[](i64 a,i64 b,i64 c,i64 d,i64 e,i64 f){return Box{{J{a,b},J{c,d},J{e,f}}};};i64 o=ONE;switch(R){
 case 1:return D(0,o,0,4*o-Q0,0,W0);case 2:return D(0,AL,0,o,0,W0);case 3:return D(0,o,0,4*o-Q0,BLO,8*o-W1);case 4:return D(0,A0,0,o,4*o,8*o-W1);case 5:return D(0,AC,0,Q0,0,S0);case 6:return D(0,AC,0,o,0,S0);
 case 7:return D(0,R0,0,o,ALO,8*o-ALO);case 8:case 10:return D(0,XF,0,o,0,o);case 9:return D(0,XF,0,o,0,TAU);case 11:return D(0,AMX,0,o,0,W0);case 12:return D(0,o,0,Q0,0,W0);case 13:return D(0,A0,0,o,BLO,8*o-W1);case 14:return D(0,o,0,Q0,BLO,8*o-W1);
 case 15:return D(A0,4*o-XF,A0,4*o-R0,A0,4*o);case 16:return D(A0,4*o-XF,A0,4*o-R0,2*o+o/2,4*o);}abort();}
static int nodeMask(int R){switch(R){case 1:return 6;case 2:return 5;case 3:return 2;case 7:case 11:case 12:case 13:return 4;case 15:case 16:return 7;}return 0;} // coordinates that are sides/angles in cells: split at integers first
static i64 cutAt(J v,bool nd){if(nd){i64 k=((v.l>>B)+1)<<B;if(k<v.h)return k;}return v.l+((v.h-v.l)>>1);}
