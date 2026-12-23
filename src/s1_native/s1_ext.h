// s1_ext.h : F itself on sorted sides a<=b<=c (cells) ; sg = type. Own derivative formulas for the angles.
#pragma once
#include "s1_regions.h"
static d CW_=0; // >cos(W0)
struct Side{T x,s,c;};
static T angT(const Side&o,const Side&p,const Side&q,int sg){ // angle opposite o
 J a1=sg>0?Hj*o.x.s:PIj-Hj*o.x.s,b=Hj*p.x.s,c=Hj*q.x.s,hf=pt(.5);J m1=(a1+b-c)*hf,m2=(a1+c-b)*hf,m3=(b+c-a1)*hf,m4=(a1+b+c)*hf;
 if(m1.h<0||m2.h<0||m3.h<0||lo(m4)>PIj.h){if(X.chk){X.skip=true;return C(0);}}
 auto sn=[](J v,bool top){d l=-v.n,h=v.h;if(l<0)v.n=0;if(v.h<0)v.h=0;(void)h;if(top&&v.h>PIj.h)v.h=PIj.h;if(-v.n>v.h)v.n=-v.h;J r=sinJ(v);if(r.n>0)r.n=0;if(r.h<0)r.h=0;return r;};
 J y=sqrtJ(sn(m1,1)*sn(m2,1)),x=sqrtJ(sn(m3,1)*sn(m4,1));J v=pt(2)*ang2J(y,x);v.h=std::min(v.h,PIj.h);T r=cst(v);
 J ca=mk(-1,1);{J z=((sg>0?o.c.s:-o.c.s)-p.c.s*q.c.s)/(p.s.s*q.s.s);J z2=cosJ(v);ca=J{std::min(z.n,z2.n),std::min(z.h,z2.h)};if(-ca.n>ca.h)ca=z2;}
 if(X.grad){J sA=sinJ(v);if(!(lo(sA)>1e-7)){GR r.g[i]=J{INF,INF};return r;}J Ao=o.s.s/(sA*p.s.s*q.s.s);if(sg<0)Ao=-Ao;J ct=pt(1);(void)ct;J Ap=(ca*p.c.s/p.s.s-q.c.s/q.s.s)/sA,Aq=(ca*q.c.s/q.s.s-p.c.s/p.s.s)/sA;
  GR r.g[i]=Hj*(Ao*o.x.g[i]+Ap*p.x.g[i]+Aq*q.x.g[i]);}
 return r;}
static T EXT(const T*x,int sg){Side s[3];for(int i=0;i<3;i++){T r=Hh(x[i]);s[i]=Side{x[i],sinT(r),cosT(r)};}J ih=pt(1)/Hj;
 if(X.chk){if(lo(x[0].s-x[1].s)>0||lo(x[1].s-x[2].s)>0)SKIP
  if(sg>0){if(lo(x[2].s-x[0].s-x[1].s)>0)SKIP}else if((x[0].s+x[1].s+x[2].s).h<8)SKIP
  if((Hj*x[0].s).h<=A0)SKIP if(lo(x[0].s)>=4-XF)SKIP if(lo(Hj*(pt(4)-x[1].s))>=0&&(Hj*(pt(4)-x[1].s)).h<=R0)SKIP
  J g=s[0].c.s*s[1].c.s-pt(CW_)*s[0].s.s*s[1].s.s;if(sg>0){if(lo(g-s[2].c.s)>=0)SKIP}else if((Hj*x[0].s).h<=AL){if(lo(g+s[2].c.s)>=0)SKIP J g2=s[0].c.s*s[2].c.s-pt(CW_)*s[0].s.s*s[2].s.s;if(lo(g2+s[1].c.s)>=0)SKIP}}
 T F=C(8)-x[0]-x[1]-x[2];F=Hh(F);for(int o=0;o<3;o++){int p=(o+1)%3,q=(o+2)%3;T A=angT(s[o],s[p],s[q],sg);if(X.skip)return C(0);F=F-Kf(x[p],x[q],kJ(ih,A),2*o);}
 return F;}
