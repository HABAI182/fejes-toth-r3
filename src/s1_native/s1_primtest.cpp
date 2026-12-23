// prints own primitives on random points (checked at 60 digits by python) + a proof that round-up is really active
#include "s1_iv.h"
#include <random>
int main(int n,char**v){round_up();if(n>1){GS=std::ldexp(1.,atoi(v[1]));GI=std::ldexp(1.,-atoi(v[1]));}init_series();std::mt19937_64 g(11);auto U=[&]{return (d)(g()>>11)*0x1p-53;};auto p=[](const char*o,d x,d y,J r){printf("%s %a %a %a %a\n",o,x,y,-r.n,r.h);};
 volatile d one=1,three=3;p("third",0,0,J{-0.0,0});printf("round %d\n",(int)(one/three>0x1.5555555555555p-2));p("H",0,0,Hj);p("PI",0,0,PIj);p("HP",0,0,HPj);
 for(int i=0;i<12000;i++){d x=U()<.5?U()*3.14159:std::pow(10.,-9*U()),s=U()*4-.8,y=(U()*6-3)*std::pow(10.,-6*U()),z=(U()*6-3)*std::pow(10.,-6*U()),q=U()<.5?U()*.99:std::pow(10.,-9*U()),t=std::pow(10.,16*U()-9);s=std::max(-1.55,std::min(3.2,s));
  p("add",y,z,pt(y)+pt(z));p("mul",y,z,pt(y)*pt(z));p("div",y,x,pt(y)/pt(x));p("sqrt",x,0,sqrtJ(pt(x)));p("sin",s,0,sinJ(pt(s)));p("cos",s,0,cosJ(pt(s)));p("S",x*x,0,Sq(pt(x*x)));p("dS",x*x,0,dSq(pt(x*x)));p("T",t,0,Tq(pt(t)));p("dT",t,0,dTq(pt(t)));p("N",q,0,Nq(pt(q)));p("dN",q,0,dNq(pt(q)));p("ang",std::fabs(y),z,ang2J(pt(std::fabs(y)),pt(z)));
  d a=U()*3,b=std::min(3.1,a+U()*std::pow(10.,-5*U()));J w=mk(a,b);p("Isin",a,b,sinJ(w));p("Icos",a,b,cosJ(w));p("IT",a,b,Tq(w));p("IN",a/3.2,b/3.2,Nq(mk(a/3.2,b/3.2)));}}
