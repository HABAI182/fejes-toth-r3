// s1_core.h : T = (smooth part s with gradient g wrt the 3 box coordinates) + (noise n, an interval without gradient).
// A quantity f on the box satisfies f(x)=S(x)+N(x), S Lipschitz with a.e. gradient in g, S in s, N in n.
#pragma once
#include "s1_iv.h"
#include "../../workspace/s1_run/orig/table.h"   /* exact integer table, checked against cert4.json and the typed table by the python audit */
struct T{J s,n;J g[3];};
struct Ctx{bool grad,rec,chk,bad,skip;uint64_t fl;d w[3];}; static thread_local Ctx X;
static const J Z0={0,0};
static inline T cst(J v){T r;r.s=v;r.n=Z0;for(auto&x:r.g)x=Z0;return r;} static inline T C(d x){return cst(pt(x));}
static inline T var(J v,int i){T r=cst(v);r.g[i]=pt(1);return r;}
static inline bool nz(J a){return a.n!=0||a.h!=0;} static inline J full(const T&a){return nz(a.n)?a.s+a.n:a.s;}
#define GR for(int i=0;i<3;i++)
static inline T operator-(const T&a){T r;r.s=-a.s;r.n=-a.n;GR r.g[i]=-a.g[i];return r;}
static inline T operator+(const T&a,const T&b){T r;r.s=a.s+b.s;r.n=nz(b.n)?a.n+b.n:a.n;if(X.grad)GR r.g[i]=a.g[i]+b.g[i];else GR r.g[i]=Z0;return r;}
static inline T operator-(const T&a,const T&b){return a+(-b);}
static inline T operator*(const T&a,const T&b){T r;r.s=a.s*b.s;r.n=Z0;if(nz(b.n))r.n=a.s*b.n;if(nz(a.n))r.n=r.n+a.n*full(b);if(X.grad)GR r.g[i]=a.g[i]*b.s+a.s*b.g[i];else GR r.g[i]=Z0;return r;}
static inline T operator/(const T&a,const T&b){T r;r.s=a.s/b.s;r.n=nz(a.n)?a.n/b.s:Z0;if(nz(b.n))abort();if(X.grad)GR r.g[i]=(a.g[i]-r.s*b.g[i])/b.s;else GR r.g[i]=Z0;return r;}
static inline T operator*(d k,const T&a){J q=pt(k);T r;r.s=q*a.s;r.n=nz(a.n)?q*a.n:Z0;GR r.g[i]=q*a.g[i];return r;}
static inline T operator+(const T&a,d k){T r=a;r.s=a.s+pt(k);return r;} static inline T operator+(d k,const T&a){return a+k;} static inline T operator-(const T&a,d k){return a+(-k);} static inline T operator-(d k,const T&a){return (-a)+k;}
static inline T operator/(d k,const T&a){return C(k)/a;}
static inline T kJ(J q,const T&a){T r;r.s=q*a.s;r.n=nz(a.n)?q*a.n:Z0;GR r.g[i]=q*a.g[i];return r;}
static inline T hu(const T&a,const T&b){T r;r.s=hu(a.s,b.s);r.n=hu(a.n,b.n);GR r.g[i]=hu(a.g[i],b.g[i]);return r;}
static inline T ch(const T&a,J v,J dv){T r;if(nz(a.n))abort();r.s=v;r.n=Z0;if(X.grad)GR r.g[i]=dv*a.g[i];else GR r.g[i]=Z0;return r;}
static inline T sq(const T&a){return ch(a,sqJ(a.s),pt(2)*a.s);}
static inline T sinT(const T&a){J c=X.grad?cosJ(a.s):Z0;return ch(a,sinJ(a.s),c);} static inline T cosT(const T&a){J c=X.grad?-sinJ(a.s):Z0;return ch(a,cosJ(a.s),c);}
static inline T sincT(const T&a){T t=sq(a);return ch(t,Sq(t.s),X.grad?dSq(t.s):Z0);} static inline T TqT(const T&t){return ch(t,Tq(t.s),X.grad?dTq(t.s):Z0);} // atan(sqrt t)/sqrt t
static inline T NqT(const T&t){return ch(t,Nq(t.s),X.grad?dNq(t.s):Z0);} static inline T sqrtT(const T&a){J v=sqrtJ(a.s);return ch(a,v,X.grad?pt(1)/(pt(2)*v):Z0);}
static inline T capT(T a,d l,d h){if(-a.s.n<l)a.s.n=-l;if(a.s.h>h)a.s.h=h;return a;} // restriction of the enclosure to the part of the box lying in [l,h] (gradient unchanged)
static inline T ang2T(const T&y,const T&x){J v=ang2J(y.s,x.s);T r=cst(v);if(X.grad){J q=sqJ(x.s)+sqJ(y.s);GR r.g[i]=(x.s*y.g[i]-y.s*x.g[i])/q;}return r;}
// min with a per-box, per-site decision "treat as noise" (uniform over all cells of the site, so that the smooth part stays continuous)
static T mn(const T&p,const T&q,int id){ if(X.fl>>id&1){T r=cst(Z0);r.n=mnJ(p.s,q.s);return r;}
 if(p.s.h<=-q.s.n)return p;if(q.s.h<=-p.s.n)return q;T r;r.s=mnJ(p.s,q.s);r.n=Z0;if(!X.grad){GR r.g[i]=Z0;return r;}
 d c=0;GR{r.g[i]=hu(p.g[i],q.g[i]);c+=pr(mag(r.g[i]),X.w[i]);}if(X.rec&&!(c<=2*(r.s.h+r.s.n)))X.fl|=1ull<<id;return r;}
// ---------- kernel in cell units (angle / (pi/8)). Cells are open: an interval [lo,hi] meets cell j iff lo<j+1 and hi>j ; a point on a node uses one side.
struct Ce{int a,b;};
static Ce cells(J v,int n){d l=-v.n,h=v.h;int a=l<0?0:l>=n?n-1:(int)std::floor(l);int b=h>=n?n-1:(int)std::ceil(h)-1;if(b<a)b=a;return Ce{a,b};}
static T loc(const T&v,int j,int n){return capT(v,j,j==n-1?1e300:j+1)-(d)j;} // last cell is continued polynomially beyond pi/2 (only infeasible points live there)
static inline T lin(const int*t,int k,const T&w){return C(t[k])+(d)(t[k+1]-t[k])*w;}
static inline T bil(const T&u,const T&v,const T&a,const T&b,const T&c,const T&e){T u0=1-u,v0=1-v;return u0*(v0*a+v*b)+u*(v0*c+v*e);}
static inline T bilc(const T&u,const T&v,d a,d b,d c,d e){ // integer corner values, written with differences (less dependency)
 return C(a)+(c-a)*u+(b-a)*v+(a-b-c+e)*(u*v);}
struct Mir{T U;int I;bool m;}; static Mir mir(const T&u,int i){return i>1?Mir{1-u,3-i,true}:Mir{u,i,false};}
// slopes dK/dDelta (in 1/rad*rad, i.e. dimensionless) for all Delta-cells in [k0,k1], sides b,c in cells; if norm: divided by c*h. ra=b/c, rm=(4-b)/c
// returns average over [0,A] measured from the end `end` (0: Delta=0, 1: Delta=pi):   end=0: [K(0)-K(A)]/A     end=1: [K(pi)-K(pi-A)]/A
static J I6; // 1/6000
static T Xav(const T&b,const T&c,const T&A,int end,bool norm,const T*ra,int id,const T*rm=0){Ce cb=cells(b.s,4),cc=cells(c.s,4),cA=cells(A.s,8);T out;bool f=true;
 for(int i=cb.a;i<=cb.b;i++)for(int j=cc.a;j<=cc.b;j++){T u=loc(b,i,4),v=loc(c,j,4);Mir p=mir(u,i),q=mir(v,j);const int*Cc=CT[p.I*2+q.I],*Rc=RT[p.I*2+q.I];bool x=p.m!=q.m;T b1,b2;
  if(norm&&j==0){T r=i==0?(ra?*ra:u/v):(i==3?(rm?*rm:(4-b)/v):p.U/v);b1=mn(r*(1-v),1-p.U,id);b2=mn(p.U,(1-v)*(1-p.U)/v,id+1);}
  else{b1=mn(p.U*(1-q.U),q.U*(1-p.U),id);T s=1-q.U;b2=mn(p.U*q.U,s*(1-p.U),id+1);if(norm){b1=b1/c;b2=b2/c;}}
  T cum=C(0);for(int n=0;n<=cA.b;n++){int k=end?7-n:n,kk=x?7-k:k;
   #define DV(a_,b_) (VT[(a_)*5+(b_)][k+1]-VT[(a_)*5+(b_)][k])
   T V;if(norm&&j==0)V=C(DV(i,1))+(d)(DV(i+1,1)-DV(i,1))*u;else{V=bilc(u,v,DV(i,j),DV(i,j+1),DV(i+1,j),DV(i+1,j+1));if(norm)V=V/c;}
   T s=8*V+(2.*(Cc[kk+1]-Cc[kk]))*b1+(2.*(Rc[kk+1]-Rc[kk]))*b2;if(!end)s=-s;
   if(n>=cA.a){T r;if(n==0)r=s;else{T An=capT(A,n,n==7?1e300:n+1);r=s+(cum-(d)n*s)/An;}out=f?r:hu(out,r);f=false;}cum=cum+s;}}
 out=kJ(I6,out);if(norm)out=kJ(pt(1)/Hj,out);return out;}
// [K(a,c,B)-K(0,c)]/a (a in radians below the bar), a inside cell 0; ra=c/a, rq=(4-c)/a
static T Dq(const T&a,const T&c,const T&B,const T&ra,const T&rq,int id){Ce cc=cells(c.s,4),cB=cells(B.s,8);T out;bool f=true;T U=a;
 for(int j=cc.a;j<=cc.b;j++){T v=loc(c,j,4);Mir q=mir(v,j);const int*Cc=CT[q.I],*Rc=RT[q.I];T sr=j==0?ra:j==3?rq:q.U/U;T b1=mn(1-q.U,sr*(1-U),id),b2=mn(q.U,(1-q.U)*(1-U)/U,id+1);
  for(int k=cB.a;k<=cB.b;k++){T w=loc(B,k,8);T V=(1-v)*(lin(VT[5+j],k,w)-(d)VT[j][0])+v*(lin(VT[6+j],k,w)-(d)VT[j+1][0]);T w1=q.m?1-w:w;int kk=q.m?7-k:k;
   T e=2*(b1*lin(Cc,kk,w1)+b2*lin(Rc,kk,w1));T r=8*V+(q.m?-e:e);out=f?r:hu(out,r);f=false;}}
 return kJ(I6,out);}
// full K / 1  (radians)
static T Kf(const T&a,const T&b,const T&D,int id){Ce ca=cells(a.s,4),cb=cells(b.s,4),cD=cells(D.s,8);T out;bool f=true;
 for(int i=ca.a;i<=ca.b;i++)for(int j=cb.a;j<=cb.b;j++){T u=loc(a,i,4),v=loc(b,j,4);Mir p=mir(u,i),q=mir(v,j);const int*Cc=CT[p.I*2+q.I],*Rc=RT[p.I*2+q.I];bool x=p.m!=q.m;T s1=1-q.U;T b1=mn(p.U*s1,q.U*(1-p.U),id),b2=mn(p.U*q.U,s1*(1-p.U),id+1);
  for(int k=cD.a;k<=cD.b;k++){T w=loc(D,k,8),w1=x?1-w:w;int kk=x?7-k:k;
   T A0=bilc(u,v,VT[i*5+j][k],VT[i*5+j+1][k],VT[i*5+5+j][k],VT[i*5+6+j][k]),A1=bilc(u,v,DV(i,j),DV(i,j+1),DV(i+1,j),DV(i+1,j+1));
   T e=.25*(b1*lin(Cc,kk,w1)+b2*lin(Rc,kk,w1));T r=A0+w*A1+(x?-e:e);out=f?r:hu(out,r);f=false;}}
 return kJ(PIj*I6,out);}
// mean slope of tau over [l,h] (cells, tau(8-x)=tau(x)): constant if one slope, else noise (per-box flag)
static J tsl(J l,J h){static const int g[8]={-1,1,1,-1,1,-1,-1,1};J v=mk(std::max(0.,-l.n),std::max(h.h,std::max(0.,-l.n)));Ce c=cells(v,8);int a=9,b=-9;for(int k=c.a;k<=c.b;k++){a=std::min(a,g[k]);b=std::max(b,g[k]);}return J{(d)-a,(d)b}*pt(16)/pt(125);}
static T tauP(const T&x){Ce c=cells(x.s,8);T out;bool f=true;static const d A[8]={0,-2,-2,4,-4,6,6,-8},B[8]={-1,1,1,-1,1,-1,-1,1};for(int k=c.a;k<=c.b;k++){T y=capT(x,k==0?-1e300:k,k==7?1e300:k+1);T r=B[k]*y+A[k];out=f?r:hu(out,r);f=false;}return out;} // tau/(0.128 pi/8), continuous piecewise linear
// mean slope between l and h (either order): exact constant if one slope is met; else the difference quotient; else (per-box flag) noise
static T tslT(const T&l,const T&h,int id){J a=mnJ(l.s,h.s),b=J{std::min(l.s.n,h.s.n),std::max(l.s.h,h.s.h)};J m=tsl(a,b);T r=cst(Z0);if(X.fl>>id&1){r.n=m;return r;}if(!(-m.n<0&&m.h>0)){r.s=m;return r;}
 T df=h-l,q=r;bool ok=lo(df.s)>0;if(ok){q=kJ(pt(16)/pt(125),(tauP(h)-tauP(l))/df);if(X.grad){d c=0;GR c+=pr(mag(q.g[i]),X.w[i]);ok=c<=2*(m.h+m.n);}q.s=J{std::min(q.s.n,m.n),std::min(q.s.h,m.h)};}
 if(ok)return q; if(X.rec)X.fl|=1ull<<id;else if(!X.chk||X.grad)X.bad=true; /* gradient or centre evaluation without a matching box decision: fail closed (no mean-value bound) */ r.n=m;return r;}
