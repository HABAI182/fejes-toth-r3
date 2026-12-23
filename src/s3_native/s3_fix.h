// s3_fix.h : exact fixed-point interval arithmetic on 64-bit integers (value = n / 2^B), bit-for-bit the arithmetic of src/s3_int_mirror_verify.py.
// Products and quotients are exact 128-bit integers, then floor / ceil.  Any result >= 2^62 sets OVF, and a box with OVF is never accepted (the python mirror has no overflow).
#pragma once
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cmath>
#include <algorithm>
#include <vector>
#include <string>
#include <intrin.h>
typedef long long i64; typedef unsigned long long u64;
struct J{i64 l,h;};
#include "s3_tables.inc"
static const i64 ONE=1ll<<B,LIM=1ll<<62; static thread_local bool OVF=false;
#ifdef COUNT
static thread_local long long cIM=0,cID=0,cAD=0,cTB=0,cIV=0;   // integer mult, integer div, add/sub, table look-ups, interval mult/div
#define CM(x) cIM+=x;
#define CD(x) cID+=x;
#define CA(x) cAD+=x;
#define CT_(x) cTB+=x;
#define CI(x) cIV+=x;
#else
#define CM(x)
#define CD(x)
#define CA(x)
#define CT_(x)
#define CI(x)
#endif
static inline i64 ov(){OVF=true;return 0;}
static inline i64 mf(i64 a,i64 b){CM(1) i64 hi;i64 lo=_mul128(a,b,&hi);i64 r=(i64)__shiftright128((u64)lo,(u64)hi,B);if((hi>>(B-2))!=(hi>>63))return ov();return r;}            // floor(a b / 2^B)
static inline i64 mc(i64 a,i64 b){return -mf(-a,b);}                                                                                                                    // ceil
static inline i64 df(i64 a,i64 b){CD(1) if(b<=0)return ov();u64 ab=a<0?0-(u64)a:(u64)a;if((ab>>(62-B))>=(u64)b)return ov();i64 hi=a>>(64-B),lo=(i64)((u64)a<<B),rem;i64 q=_div128(hi,lo,b,&rem);return rem<0?q-1:q;} // floor(a 2^B / b), b>0
static inline i64 dc(i64 a,i64 b){return -df(-a,b);}
static inline i64 mi(i64 k,i64 a){CM(1) i64 hi,lo=_mul128(k,a,&hi);if(hi!=(lo>>63)||lo>LIM||lo<-LIM)return ov();return lo;}
static inline i64 chk(i64 a){if(a>LIM||a<-LIM)return ov();return a;}
static inline J pt(i64 x){return J{x,x};} static inline J I_(i64 k){return J{k*ONE,k*ONE};}
static inline J operator-(J a){return J{-a.h,-a.l};} static inline J operator+(J a,J b){CA(2) return J{chk(a.l+b.l),chk(a.h+b.h)};} static inline J operator-(J a,J b){CA(2) return J{chk(a.l-b.h),chk(a.h-b.l)};}
static inline J operator*(J a,J b){CI(1)
 if(a.l>=0){if(b.l>=0)return J{mf(a.l,b.l),mc(a.h,b.h)};if(b.h<=0)return J{mf(a.h,b.l),mc(a.l,b.h)};return J{mf(a.h,b.l),mc(a.h,b.h)};}
 if(a.h<=0){if(b.l>=0)return J{mf(a.l,b.h),mc(a.h,b.l)};if(b.h<=0)return J{mf(a.h,b.h),mc(a.l,b.l)};return J{mf(a.l,b.h),mc(a.l,b.l)};}
 if(b.l>=0)return J{mf(a.l,b.h),mc(a.h,b.h)};if(b.h<=0)return J{mf(a.h,b.l),mc(a.l,b.l)};
 return J{std::min(mf(a.l,b.h),mf(a.h,b.l)),std::max(mc(a.l,b.l),mc(a.h,b.h))};}
static inline J operator/(J a,J b){CI(1) return J{df(a.l,a.l>=0?b.h:b.l),dc(a.h,a.h>=0?b.l:b.h)};}    // needs b.l>0 (else OVF)
static inline J kI(i64 k,J a){return k>=0?J{mi(k,a.l),mi(k,a.h)}:J{mi(k,a.h),mi(k,a.l)};}             // exact
static inline J hf(J a){return J{a.l>>1,-((-a.h)>>1)};}
static inline J hu(J a,J b){return J{std::min(a.l,b.l),std::max(a.h,b.h)};}
static inline J sqJ(J a){CI(1) if(a.l>=0)return J{mf(a.l,a.l),mc(a.h,a.h)};if(a.h<=0)return J{mf(a.h,a.h),mc(a.l,a.l)};i64 m=std::max(-a.l,a.h);return J{0,mc(m,m)};}
static inline i64 mag(J a){return std::max(-a.l,a.h);}
// ---- table look-up at one point: value bounds v0<=f<=v1 and derivative bounds g0<=f'<=g1
struct Pt{i64 v0,v1,g0,g1;int k;};
static inline Pt look(int t,i64 x){CT_(1) const TabD&T=TAB[t];int s=B-T.sh;i64 k=x>>s;if(k<T.k0||k>T.k1){ov();return Pt{0,0,0,0,0};}const i64*e=T.e[k-T.k0];i64 d=x-((2*k+1)<<(s-1));
 i64 p=mf(e[2],d),v=e[0]+mf(e[1]+p,d),g=e[1]+2*p;return Pt{v-e[3],v+e[3],g-e[4],g+e[4],(int)k};}
struct FD{J v,g;};
// f and f' on [l,h].  SIN rises to x=4 then falls, all others are monotone; f' is monotone except across the bracket [KA,KB) (COS, SNC, ATQ), where a global lower bound is used
static FD tab(int t,J x){Pt a=look(t,x.l),b=x.h==x.l?a:look(t,x.h);FD r{J{std::min(a.v0,b.v0),std::max(a.v1,b.v1)},J{std::min(a.g0,b.g0),std::max(a.g1,b.g1)}};
 if(t==SIN&&a.k<256&&b.k>=256)r.v.h=ONE;
 if(t==COS&&a.k<COS_KB&&b.k>=COS_KA)r.g.l=COS_MIN;else if(t==SNC&&a.k<SNC_KB&&b.k>=SNC_KA)r.g.l=SNC_MIN;else if(t==ATQ&&a.k<ATQ_KB&&b.k>=ATQ_KA)r.g.l=ATQ_MIN;return r;}
static FD tabE(int t,J x){ // even functions (ATQ, ASQ, VRC, SNC), any sign of the argument
 if(x.l>=0)return tab(t,x);if(x.h<=0){FD r=tab(t,-x);r.g=-r.g;return r;}FD r=tab(t,J{0,std::max(-x.l,x.h)});i64 m=mag(r.g);r.g=J{-m,m};return r;}
static Pt sqp(i64 x){if(x<=0)return Pt{0,0,0,LIM,0};int k=0;while(x<(ONE>>2)){x<<=2;k++;}Pt p=look(SQT,x);p.v0>>=k;p.v1=-((-p.v1)>>k);p.g0<<=k;p.g1<<=k;return p;} // sqrt x = 2^-k sqrt(4^k x)
static FD sqT(J x){if(x.l<0)x.l=0;Pt a=sqp(x.l),b=x.h==x.l?a:sqp(x.h);return FD{J{a.v0,b.v1},J{b.g0,a.g1}};}
// angle (in cells, 0..4) of the point (x,y) of the closed first quadrant
static J quo(i64 y,i64 x){J z=J{df(y,x),dc(y,x)};Pt a=look(ATQ,z.l),b=z.h==z.l?a:look(ATQ,z.h);return J{mf(z.l,b.v0),mc(z.h,a.v1)};} // atan(y/x)/h , 0<=y<=x
static J ang1(i64 y,i64 x){if(y<=0)return J{0,x>0?0:4*ONE};if(y<=x)return quo(y,x);J r=quo(x,y);return J{4*ONE-r.h,4*ONE-r.l};}
static J ang2J(J y,J x){ // y>=0 : angle in [0,8]
 if(y.l<0)y.l=0;if(y.h<0)y.h=0; if(y.l==0&&x.l<=0&&x.h>=0)return J{0,8*ONE};
 i64 lo=x.h>=0?ang1(y.l,x.h).l:8*ONE-ang1(y.h,-x.h).h,hi=x.l>=0?ang1(y.h,x.l).h:8*ONE-ang1(y.l,-x.l).l;return J{lo,hi};}
// ---- T = smooth part s with slope vector g (3 box coordinates) + noise n.  Meaning: value(x)=S(x)+N(x), S(x) in s, N(x) in n, S(x)-S(y)=sum q_i (x_i-y_i) with q_i in g_i
struct T{J s,n;J g[3];unsigned char gm;bool hn;};struct R{T t;bool inf;};   // R: a ratio that may be unbounded above (then only t.s.l is meaningful)
struct Ctx{bool grad,chk,nv,bad,skip;unsigned fl,fz,und,con;i64 w[3];}; static thread_local Ctx X;
static const J Z0={0,0};
#define GR for(int i=0;i<3;i++)
#define GM(t) GR if((t).gm>>i&1)
static inline T cst(J v){T r;r.s=v;r.n=Z0;GR r.g[i]=Z0;r.gm=0;r.hn=false;return r;} static inline T C(i64 k){return cst(I_(k));}
static inline T var(J v,int i){T r=cst(v);if(X.grad){r.g[i]=pt(ONE);r.gm=(unsigned char)(1<<i);}return r;}
static inline J full(const T&a){return a.hn?a.s+a.n:a.s;}
static T operator-(const T&a){T r;r.s=-a.s;r.n=-a.n;r.hn=a.hn;r.gm=a.gm;GR r.g[i]=-a.g[i];return r;}
static inline J addz(bool p,J a,bool q,J b){return p?(q?a+b:a):(q?b:Z0);}
static T operator+(const T&a,const T&b){T r;r.s=a.s+b.s;r.n=addz(a.hn,a.n,b.hn,b.n);r.hn=a.hn||b.hn;r.gm=a.gm|b.gm;GR r.g[i]=addz(a.gm>>i&1,a.g[i],b.gm>>i&1,b.g[i]);return r;}
static T operator-(const T&a,const T&b){return a+(-b);}
static T operator+(const T&a,i64 k){T r=a;r.s=a.s+I_(k);return r;} static T operator+(i64 k,const T&a){return a+k;} static T operator-(const T&a,i64 k){return a+(-k);} static T operator-(i64 k,const T&a){return (-a)+k;}
static T operator*(const T&a,const T&b){T r;r.s=a.s*b.s;r.hn=a.hn||b.hn;r.n=Z0;if(b.hn)r.n=a.s*b.n;if(a.hn)r.n=r.n+a.n*full(b);r.gm=a.gm|b.gm;
 GR{bool p=a.gm>>i&1,q=b.gm>>i&1;r.g[i]=addz(p,p?a.g[i]*b.s:Z0,q,q?a.s*b.g[i]:Z0);}return r;}
static T operator/(const T&a,const T&b){T r;if(b.hn)abort();r.s=a.s/b.s;r.hn=a.hn;r.n=a.hn?a.n/b.s:Z0;r.gm=a.gm|b.gm;GR{bool p=a.gm>>i&1,q=b.gm>>i&1;r.g[i]=(p||q)?addz(p,a.g[i],q,q?-(r.s*b.g[i]):Z0)/b.s:Z0;}return r;}
static T kT(i64 k,const T&a){T r;r.s=kI(k,a.s);r.hn=a.hn;r.n=a.hn?kI(k,a.n):Z0;r.gm=a.gm;GR r.g[i]=(a.gm>>i&1)?kI(k,a.g[i]):Z0;return r;}
static T hu(const T&a,const T&b){T r;r.s=hu(a.s,b.s);r.n=hu(a.n,b.n);r.hn=a.hn||b.hn;r.gm=a.gm|b.gm;GR r.g[i]=hu(a.g[i],b.g[i]);return r;}
static T ch(const T&a,FD f){if(a.hn)abort();T r=cst(f.v);r.gm=a.gm;GM(a)r.g[i]=f.g*a.g[i];return r;}
static T fn(int t,const T&a){return ch(a,tab(t,a.s));} static T fe(int t,const T&a){return ch(a,tabE(t,a.s));} static T sqrtT(const T&a){if(a.gm&&a.s.l<=0)X.bad=true;return ch(a,sqT(a.s));}
static T sq(const T&a){return ch(a,FD{sqJ(a.s),kI(2,a.s)});}
static T capT(T a,i64 l,i64 h){if(a.s.l<l)a.s.l=l;if(a.s.h>h)a.s.h=h;return a;}
static T ang2T(const T&y,const T&x){T r=cst(ang2J(y.s,x.s));r.gm=y.gm|x.gm;if(r.gm){J q=IHj/(sqJ(x.s)+sqJ(y.s)),p1=x.s*q,p2=y.s*q;GR{bool p=y.gm>>i&1,o=x.gm>>i&1;r.g[i]=addz(p,p?p1*y.g[i]:Z0,o,o?-(p2*x.g[i]):Z0);}}return r;}
static R fin(const T&a){return R{a,false};}
static R rdiv(const T&a,const T&b){if(b.s.l>0)return R{a/b,false};T r=cst(J{a.s.l<=0?0:b.s.h>0?df(a.s.l,b.s.h):LIM,LIM});return R{r,true};}  // a>=0 , b>=0
static R radd(const R&a,const T&b){if(!a.inf)return R{a.t+b,false};R r=a;if(a.t.s.l<LIM)r.t.s.l=a.t.s.l+b.s.l;return r;}
