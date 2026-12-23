// s1_dump_author.cpp : evaluates the author's UNMODIFIED regions.h on random points / small boxes and prints the enclosures (checked at 70 digits by python)
#define NOMAIN
#include "../../workspace/s1_run/orig/shell.cpp"
#include <random>
int main(int,char**v){REG=atoi(v[1]);std::mt19937_64 g(REG*7919+atoi(v[2]));auto U=[&]{return (double)(g()>>11)*0x1p-53;};int N=atoi(v[3]);
 for(int it=0;it<N;it++){B3 p,b;for(int i=0;i<3;i++){double l=DOM[REG][2*i],h=DOM[REG][2*i+1],z=U(),x=z<.3?l+(h-l)*std::pow(10.,-6*U()):z<.45?h-(h-l)*std::pow(10.,-6*U()):l+(h-l)*U(),e=(h-l)*std::pow(10.,-1-6*U());
   double node=0.39269908169872414;if((REG==1||REG==3)&&i==1&&U()<.2)x=std::min(h,std::max(l,node*(1+(int)(3*U()))+(U()-.5)*1e-5));if(REG==7&&i==2&&U()<.2)x=std::min(h,std::max(l,node*(1+(int)(7*U()))+(U()-.5)*1e-5));
   p.x[i]=I(x);b.x[i]=I(std::max(l,x-e*U()),std::min(h,x+e*U()));}
  if(REG==3&&U()<.8){double c=p.x[1].lo,a=a0*(U()<.3?std::pow(10.,-6*U()):U()),tt=std::min(1.,a/std::max(c,1e-9)),e=tt*std::pow(10.,-1-5*U());p.x[0]=I(tt);b.x[0]=I(std::max(0.,tt-e*U()),std::min(1.,tt+e*U()));}
  auto ev=[&](const B3&q,int&st,I&g2)->I{st=0;g2=I(0);I s,a,d,g1;auto*x=q.x;switch(REG){case 1:return C1(x[0],x[1],x[2],st);case 2:return C1m(x[0],x[1],x[2],st);case 3:return C2p(x[0],x[1],x[2],st,s,a);case 4:return C2m(x[0],x[1],x[2],st,d);
   case 5:C5p(x[0],x[1],x[2],g1,g2);return g1;case 6:return C5m(x[0],x[2]);case 7:return C3(x[0],x[1],x[2],st,X0,a0);case 8:return C4(x[0],x[1],x[2],1,1);case 9:return C4(x[0],x[1],x[2],1,-1);case 10:return C4(x[0],x[1],x[2],-1,1);
   case 11:return C1A(x[0],x[1],x[2],st);case 12:return C1B(x[0],x[1],x[2],st);case 13:return C2A(x[0],x[1],x[2],st,s);case 14:return C2B(x[0],x[1],x[2],st,s,a);}return I(0);};
  int s1,s2;I h1,h2;I r1=ev(p,s1,h1),r2=ev(b,s2,h2);printf("%d %a %a %a | %d %a %a %a | %d %a %a %a\n",REG,p.x[0].lo,p.x[1].lo,p.x[2].lo,s1,r1.lo,r1.hi,h1.lo,s2,r2.lo,r2.hi,h2.lo);}}
