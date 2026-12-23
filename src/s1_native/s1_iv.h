// s1_iv.h : independent rigorous arithmetic. Hardware directed rounding (MXCSR = round up), interval stored as (-lo,hi). NO libm transcendental is used:
// sinc, cos, atan, asin quotients come from Taylor polynomials with proven tails, evaluated in the same directed arithmetic.
#pragma once
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <algorithm>
#include <vector>
#include <xmmintrin.h>
#include <limits>
typedef double d; static const d INF=std::numeric_limits<double>::infinity();
static inline void round_up(){_mm_setcsr((_mm_getcsr()&~0x6000u)|0x4000u);}
struct J{d n,h;}; // the interval [-n,h]
static d GS=0,GI=0; // optional outward rounding to multiples of 2^-p (simulates integer/dyadic arithmetic): GS=2^p, GI=2^-p
static inline d gr(d x){ if(GS==0||!(std::fabs(x)<1e6))return x; return std::ceil(x*GS)*GI; }   // x*GS exact (power of two) ; ceil exact
static inline J fx(d n,d h){ if(n!=n)n=INF; if(h!=h)h=INF; return J{gr(n),gr(h)}; }
static inline J mk(d l,d h){return J{-l,h};} static inline J pt(d x){return J{-x,x};} static inline d lo(J a){return -a.n;}
static inline J operator-(J a){return J{a.h,a.n};}
static inline J operator+(J a,J b){return fx(a.n+b.n,a.h+b.h);} static inline J operator-(J a,J b){return fx(a.n+b.h,a.h+b.n);}
static inline d pr(d x,d y){return (x==0||y==0)?0:x*y;}
#ifdef COUNT
static thread_local long long OPC=0,OPE=0,OPL=0;struct Meter{long long s;Meter():s(OPC){}~Meter(){OPE+=OPC-s;}};
#define MET Meter mt_;
#define CNT OPC++;
#else
#define CNT
#define MET
#endif
static inline J operator*(J a,J b){CNT d al=-a.n,bl=-b.n; if(al>=0&&bl>=0)return fx(pr(a.n,bl),pr(a.h,b.h));
 return fx(std::max(std::max(pr(a.n,bl),pr(a.n,b.h)),std::max(pr(-a.h,bl),pr(-a.h,b.h))),std::max(std::max(pr(al,bl),pr(al,b.h)),std::max(pr(a.h,bl),pr(a.h,b.h))));}
static inline J operator/(J a,J b){CNT d bl=-b.n; if(!(bl>0)){ if(bl==0&&b.h>0&&-a.n>=0) return fx(b.h==INF?0:a.n/b.h,a.h==0?0:INF); return J{INF,INF}; }
 if(b.h==INF)return -a.n>=0?fx(0,a.h/bl):J{INF,INF};
 return fx(std::max(a.n/bl,a.n/b.h),std::max(a.h/bl,a.h/b.h));}
static inline J hu(J a,J b){return J{std::max(a.n,b.n),std::max(a.h,b.h)};}
static inline J mnJ(J a,J b){return J{std::max(a.n,b.n),std::min(a.h,b.h)};}
static inline d mag(J a){return std::max(std::fabs(a.n),std::fabs(a.h));}
static inline J sqJ(J a){d l=-a.n,h=a.h; if(l>=0)return fx(-l*l,h*h); if(h<=0)return fx((-h)*h,l*l); return fx(0,std::max(l*l,h*h));}
static inline d sqlo(d x){ if(!(x>0))return 0; d s=std::sqrt(x); return -(-s+5e-324);} // sqrt rounded up, minus one ulp : a lower bound
static inline J sqrtJ(J a){return fx(-sqlo(-a.n),a.h>0?std::sqrt(a.h):0);}
static const J PIj=mk(3.141592653589793,3.1415926535897936),Hj=mk(0.39269908169872414,0.3926990816987242),HPj=mk(1.5707963267948966,1.5707963267948968);
static J cS[20],cC[20],cT[20],cN[24]; static int NS=18,NC=18,NT=13,NN=13; static d tailS=1e-24,tT0=1e-19,tT1=2e-18,tN1=1e-18;
// low-degree set (for 24-bit grids): cos/sinc degree 9 in t: 11^10/20! < 1.1e-8 ; atan deg 5: .04^6/13 < 1e-9, derivative 6*.04^5/13 < 5e-8 ; asin' deg 5: sum_{k>=6} k c_k .04^(k-1) < 2e-8
static void low_degree(){NS=NC=9;tailS=1.1e-8;NT=5;tT0=1e-9;tT1=5e-8;NN=5;tN1=2e-8;}
static void init_series(){ // must run in round-up mode
 J f=pt(1); cC[0]=pt(1); for(int k=0;k<20;k++){ if(k)f=f*pt(2*k); if(k)cC[k]=(k&1)?-(pt(1)/f):pt(1)/f; f=f*pt(2*k+1); cS[k]=(k&1)?-(pt(1)/f):pt(1)/f; }
 for(int k=0;k<20;k++)cT[k]=(k&1)?-(pt(1)/pt(2*k+1)):pt(1)/pt(2*k+1);
 J b=pt(1); for(int k=0;k<24;k++){cN[k]=b/pt(2*k+1); b=b*pt(2*k+1)/pt(2*k+2);} }
static inline J horner(const J*c,int n,J t){J r=c[n];for(int k=n-1;k>=0;k--)r=r*t+c[k];return r;}
static inline J horner1(const J*c,int n,J t){J r=c[n]*pt(n);for(int k=n-1;k>=1;k--)r=r*t+c[k]*pt(k);return r;} // derivative
// t=x^2 in [0,11], NESTED form (stable at any precision): S=1-t/(2*3)(1-t/(4*5)(...)), C=1-t/(1*2)(1-t/(3*4)(...)), S'=-(1/6)(1-(2/1)t/(4*5)(1-(3/2)t/(6*7)(...))).
// Truncation after degree NS: first omitted term 11^19/38! < 2e-25 (S, S' smaller); alternating with decreasing terms => |tail| <= first omitted term < tailS
static inline J tail(J r,d e){return fx(r.n+e,r.h+e);}
static J nestS(J t){J r=pt(1);for(int k=NS;k>=1;k--)r=pt(1)-t/pt(2*k*(2*k+1))*r;return r;} static J nestC(J t){J r=pt(1);for(int k=NC;k>=1;k--)r=pt(1)-t/pt(2*k*(2*k-1))*r;return r;}
static J nestS1(J t){J r=pt(1);for(int k=NS-1;k>=1;k--)r=pt(1)-t*pt(k+1)/pt((d)k*(2*k+2)*(2*k+3))*r;return -(r/pt(6));}
static J S0(d t){MET return tail(nestS(pt(t)),tailS);} static J S1(d t){MET return tail(nestS1(pt(t)),tailS);} static J C0(d t){MET return tail(nestC(pt(t)),tailS);}
// S(t)=sinc(sqrt t): S decreasing, S' increasing for t<=20 (S^(n) ~ (-1)^n j_n(x)/(2x)^n , first zeros of j_1,j_2 at 4.49,5.76)
static J Sq(J t){d l=std::max(0.,-t.n),h=t.h; if(!(h<=11))return mk(-1,1); J a=S0(h),b=S0(l); return J{a.n,std::min(1.,b.h)};}
static J dSq(J t){d l=std::max(0.,-t.n),h=t.h; if(!(h<=11))return mk(-1,1); J a=S1(l),b=S1(h); return J{a.n,b.h};}
static J cosJ(J x){d l=-x.n,h=x.h,al=std::fabs(l),ah=std::fabs(h); if(!(std::max(al,ah)<=3.3))return mk(-1,1); J a=C0(0),b; a=J{0,0};
 auto cp=[&](d y){J s=sqJ(pt(y)); return hu(C0(-s.n),C0(s.h));}; // cos at the point y (s: tiny interval, cos(sqrt) monotone for y<=pi, and hull covers beyond up to 1e-16-size turning error handled by m=-1)
 a=cp(al);b=cp(ah); J r=hu(a,b); if(l<=0&&h>=0)r.h=1; if(std::max(al,ah)>=3.141592653589793)r.n=1; r.h=std::min(r.h,1.);r.n=std::min(r.n,1.);return r;}
static J sinJ(J x){d l=-x.n,h=x.h; if(!(l>=-1.6&&h<=3.3))return mk(-1,1); auto sp=[&](d y){J s=sqJ(pt(y)); return pt(y)*hu(S0(-s.n),S0(s.h));};
 J r=hu(sp(l),sp(h)); if(l<=1.5707963267948968&&h>=1.5707963267948966)r.h=1; if(l<=-1.5707963267948966)r.n=1; r.h=std::min(r.h,1.);r.n=std::min(r.n,1.);return r;}
// T(t)=atan(sqrt t)/sqrt t = int_0^1 ds/(1+t s^2): completely monotone. Three argument halvings y->y/(1+sqrt(1+y^2)), then the alternating series for t<=0.04
static J T0(d t){ // t>=0 finite
 J q=pt(1),z=pt(t); for(int i=0;i<3;i++){ if(lo(z)<0)z.n=0; if(z.h<=0.04)break; J k=pt(1)+sqrtJ(pt(1)+z); q=q*pt(2)/k; z=z/(k*k); }
 d zl=std::max(0.,-z.n),zh=z.h; J a=horner(cT,NT,pt(zh)),b=horner(cT,NT,pt(zl)); d tl=tT0; return q*J{a.n+tl,b.h+tl}; } // tail <= .04^14/29 < 1e-20
static J T1(d t){ if(t<=0.04)return tail(horner1(cT,NT,pt(t)),tT1); /* 14*.04^13/29 < 4e-19 */ return (pt(1)/(pt(1)+pt(t))-T0(t))/(pt(2)*pt(t)); }
static J Tq(J t){MET d l=std::max(0.,-t.n),h=t.h; J b=T0(l<1e300?l:1e300); if(!(h<1e300))return J{0,b.h}; J a=T0(h); return J{std::min(0.,a.n),std::min(1.,b.h)};}
static J dTq(J t){MET d l=std::max(0.,-t.n),h=t.h; J a=T1(l<1e300?l:1e300); if(!(h<1e300))return J{a.n,0}; J b=T1(h); return J{a.n,std::min(0.,b.h)};}
// N(t)=asin(sqrt t)/sqrt t : all Taylor coefficients positive => N,N' increasing.  N(t)=T(t/(1-t))/sqrt(1-t)
static J N0(d t){J o=pt(1)-pt(t); J y=pt(t)/o; J r=hu(T0(std::max(0.,-y.n)),T0(y.h)); return r/sqrtJ(o);}
static J N1(d t){ if(t<=0.04){J r=horner1(cN,NN,pt(t)); return J{r.n,r.h+tN1};} /* coefficients<1/29 : sum_{k>=14} k .04^(k-1)/29 < 1e-18 */ return (pt(1)/sqrtJ(pt(1)-pt(t))-N0(t))/(pt(2)*pt(t)); }
static J Nq(J t){MET d l=std::max(0.,-t.n),h=t.h; if(!(h<0.999))return J{-1,INF}; J a=N0(l),b=N0(h); return J{std::min(-1.,a.n),b.h};}
static J dNq(J t){MET d l=std::max(0.,-t.n),h=t.h; if(!(h<0.999))return J{0,INF}; J a=N1(l),b=N1(h); return J{std::min(0.,a.n),b.h};}
static J atanP(J y){ // atan on an interval (any sign), via odd monotone extension
 auto p=[&](d x)->J{ if(!(std::fabs(x)<1e150))return x>0?mk(1.57,1.5707963267948968):mk(-1.5707963267948968,-1.57); J s=sqJ(pt(x)); return pt(x)*hu(T0(-s.n),T0(s.h));};
 J a=p(-y.n),b=p(y.h); return J{a.n,b.h};}
static J ang2P(d y,d x){ // angle of (x,y), y>=0, in [0,pi]
 if(y<=0)return x>0?mk(0,0):(x<0?PIj:mk(0,PIj.h)); if(std::fabs(x)<=y)return HPj-atanP(pt(x)/pt(y)); if(x>0)return atanP(pt(y)/pt(x)); return PIj-atanP(pt(y)/pt(-x));}
static J ang2J(J y,J x){MET d yl=std::max(0.,-y.n),yh=std::max(0.,y.h); if(!(yh<INF&&x.h<INF&&x.n<INF))return mk(0,PIj.h); if(yl==0&&-x.n<=0&&x.h>=0)return mk(0,PIj.h); J r=hu(hu(ang2P(yl,-x.n),ang2P(yl,x.h)),hu(ang2P(yh,-x.n),ang2P(yh,x.h))); if(r.n>0)r.n=0; r.h=std::min(r.h,PIj.h); return r;}
