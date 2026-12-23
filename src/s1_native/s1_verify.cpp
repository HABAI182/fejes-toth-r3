// s1_verify.cpp : independent directed-rounding branch and bound for all 14 shell regions + exterior.
// usage: s1_verify REGION [-j threads] [-t] [-a0 ..] [-w0 ..] [-s0 ..] [-q0 ..] [-xf ..] [-r0 ..] [-p bits] [-first] [-max N]    REGION=1..14, 15 (exterior type +), 16 (exterior type -)
#include "s1_ext.h"
#include <thread>
#include <mutex>
#include <atomic>
#include <random>
#include <chrono>
#include <string>
struct Box{J x[3];};
static int REG;static bool FIRST=false;static int NODE[3]={0,0,0};static d SCL[3]={1,1,1};static long long MAXB=400000000;static bool SMART=true;
static d SHIFT=0;static T ev0(const T*x);static T ev(const T*x){T r=ev0(x);return SHIFT==0?r:r-SHIFT;}
static T ev0(const T*x){switch(REG){case 1:return R1(x);case 2:return R2(x);case 3:return R3(x);case 4:return R4(x);case 7:return R7(x);case 8:return R8(x);case 9:return R9(x);case 10:return R10(x);case 11:return R11(x);case 12:return R12(x);case 13:return R13(x);case 14:return R14(x);case 15:return EXT(x,1);case 16:return EXT(x,-1);}abort();}
static void put(const Box&b,T*x){GR x[i]=var(b.x[i],i);}
static int test0(const Box&b,d&val,int&dim);
static int test(const Box&b,d&val,int&dim){
#ifdef COUNT
 long long s=OPC;int r=test0(b,val,dim);if(r)OPL+=OPC-s;return r;
#else
 return test0(b,val,dim);
#endif
}
static int test0(const Box&b,d&val,int&dim){ // 1 proved, 2 outside, 0 undecided
 if(REG==5){J g2,g1=clP(b.x[0],b.x[1],b.x[2],g2);val=std::min(lo(g1),lo(g2));return val>0;} if(REG==6){val=lo(clM(b.x[0],b.x[2]));return val>0;}
 d w[3];GR w[i]=b.x[i].h+b.x[i].n;dim=0;GR if(w[i]*SCL[i]>w[dim]*SCL[dim])dim=i;
 X=Ctx{!FIRST,!FIRST,true,false,false,0,{w[0],w[1],w[2]}};T x[3];put(b,x);T r=ev(x);if(X.skip)return 2;if(X.bad)return 0;d v=lo(full(r));if(v>0){val=v;return 1;}if(FIRST)return 0;
 if(X.fl){uint64_t f=X.fl;X=Ctx{true,false,true,false,false,f,{w[0],w[1],w[2]}};r=ev(x);if(X.skip)return 2;if(X.bad)return 0;v=std::max(v,lo(full(r)));if(v>0){val=v;return 1;}}
 // mean value form with the optimal (Baumann) centre
 Box c;d sl=0;d best=-1;int bd=dim;bool ok=true;GR{d gl=-r.g[i].n,gh=r.g[i].h,l=-b.x[i].n,h=b.x[i].h,m;if(!(gl>-INF&&gh<INF)){ok=false;bd=i;best=INF;break;}
   if(gl>=0)m=l;else if(gh<=0)m=h;else{m=l+(h-l)*(gh/(gh-gl));m=std::min(h,std::max(l,m));}c.x[i]=pt(m);
   d t=std::max(gh>0?gh*(m-l):0.,gl<0?(-gl)*(h-m):0.);sl+=t;d cr=(gh-gl)*w[i];if(cr>best){best=cr;bd=i;}} // m-l, h-m rounded up (round-up mode): safe
 if(ok&&sl<INF){uint64_t f=X.fl;X=Ctx{false,false,false,false,false,f,{0,0,0}};T y[3];put(c,y);T z=ev(y);if(!X.bad){d u=-(z.s.n+r.n.n+sl);if(u>v)v=u;}}
 if(ok&&SMART&&w[bd]*SCL[bd]>.02*w[dim]*SCL[dim])dim=bd; if(v>0){val=v;return 1;}return 0;}
static std::atomic<long long> NB,OKC,SKC,FAILC;static std::mutex MU;static std::atomic<long long> OPS{0},OPES{0},OPLS{0};static d WORST=INF;static d MINE[3]={INF,INF,INF};static int MAXD=0;static Box FB;
static d pickcut(d l,d h,int i){if(NODE[i])for(d k=std::floor(l)+1;k<h;k+=1)return k; return l+(h-l)*.5;}
struct St{d e[3];int dep;};static thread_local St ST={{INF,INF,INF},0};
static void rec(const Box&b,int dep,long long*c,d&wst){c[0]++;ST.dep=std::max(ST.dep,dep);GR ST.e[i]=std::min(ST.e[i],b.x[i].h+b.x[i].n);d v=0;int m=0;int r=test(b,v,m);if(r==1){c[1]++;wst=std::min(wst,v);return;}if(r==2){c[2]++;return;}
 if(dep>=70||FAILC>20||c[0]>MAXB){FAILC++;std::lock_guard<std::mutex>g(MU);if(FAILC==1)FB=b;return;}
 Box p=b,q=b;d z=pickcut(-b.x[m].n,b.x[m].h,m);p.x[m].h=z;q.x[m].n=-z;rec(p,dep+1,c,wst);rec(q,dep+1,c,wst);}
static void worker(std::vector<std::pair<Box,int>>*tasks,std::atomic<size_t>*nx){round_up();long long c[3]={0,0,0};d w=INF;for(;;){size_t i=(*nx)++;if(i>=tasks->size())break;rec((*tasks)[i].first,(*tasks)[i].second,c,w);}NB+=c[0];OKC+=c[1];SKC+=c[2];std::lock_guard<std::mutex>g(MU);WORST=std::min(WORST,w);
#ifdef COUNT
OPS+=OPC;OPES+=OPE;OPLS+=OPL;
#endif
GR MINE[i]=std::min(MINE[i],ST.e[i]);MAXD=std::max(MAXD,ST.dep);}
int main(int n,char**v){REG=atoi(v[1]);int nt=24;bool tst=false,acs=false;d PB=0;for(int i=2;i<n;i++){std::string s=v[i];auto nx=[&]{return atof(v[++i]);};if(s=="-j")nt=(int)nx();else if(s=="-t")tst=true;else if(s=="-a0")A0=nx();else if(s=="-w0")W0=nx();else if(s=="-s0")S0c=nx();else if(s=="-q0")Q0=nx();else if(s=="-xf")XF=nx();else if(s=="-r0")R0=nx();else if(s=="-p")PB=nx();else if(s=="-ac"){AC=nx();acs=true;}else if(s=="-w1")W1=nx();else if(s=="-al")AL=nx();else if(s=="-shift")SHIFT=nx();else if(s=="-low")low_degree();else if(s=="-first")FIRST=true;else if(s=="-max")MAXB=(long long)nx();else if(s=="-nosmart")SMART=false;else{printf("bad option %s\n",v[i]);return 2;}}
 if(!acs)AC=A0;round_up();if(PB>0){GS=std::ldexp(1.,(int)PB);GI=std::ldexp(1.,-(int)PB);}
 I6=pt(1)/pt(6000);init_series();CW_=cosJ(pt(W0)).h;
 // domains (outward-rounded supersets of the author's charts, sides in cells)
 d ih=2.546479089470326,amx=std::min(4.,1.0001*ih*std::atan(std::tan(Q0)/std::cos(W0))),alo=.99*2*std::asin(std::sqrt(std::max(0.,std::pow(std::sin(AC/2),2)-std::pow(std::sin(R0),2))));alo*=2.5464790;d HP_=1.5707963267948966,BT=W1==.38?2.7616:3.1415926535897936-W1;d qc=Q0*ih,ac=A0*ih,qup=4-qc*.999; // [4-q] overlap of the charts: 0.1%
 d D[17][6]={{0},{0,1,0,qup,0,W0},{0,std::min(4.,AL*ih),0,1,0,W0},{0,1,0,qup,1.0,BT},{0,ac,0,1,HP_,BT},{0,AC*(1+0x1p-10),0,Q0*(1+0x1p-10),0,S0c*(1+0x1p-10)},{0,AC*(1+0x1p-10),0,1,0,S0c*(1+0x1p-10)},{0,R0*ih,0,1,alo,8-alo},{0,XF,0,1,0,1},{0,XF,0,1,0,.45},{0,XF,0,1,0,1},{0,amx,0,1,0,W0},{0,1,0,qc,0,W0},{0,ac,0,1,1.0,BT},{0,1,0,qc,1.0,BT},{0,4,0,4,0,4},{0,4,0,4,0,4}};
 Box b;GR b.x[i]=mk(D[REG][2*i],D[REG][2*i+1]);if(REG==1||REG==3){NODE[1]=1;SCL[1]=.3;}if(REG==2){NODE[0]=1;SCL[0]=.3;}if(REG==7){NODE[2]=1;SCL[2]=.3;}if(REG==7&&!(R0<AC*.49)){printf("need r0<ac/2\n");return 2;}if(REG>=15){NODE[0]=NODE[1]=NODE[2]=1;}
 if(tst){ // random points and small boxes for the external 60-digit check
  std::mt19937_64 g(REG*1000+7);auto U=[&]{return (d)(g()>>11)*0x1p-53;};for(int it=0;it<4000;it++){Box p,q;GR{d l=-b.x[i].n,h=b.x[i].h,x=U()<.3?l+(h-l)*std::pow(10.,-6*U()):(U()<.15?h-(h-l)*std::pow(10.,-6*U()):l+(h-l)*U());d e=(h-l)*std::pow(10.,-1-6*U());if(U()<.1)x=std::min(h,std::max(l,std::floor(x)+(U()-.5)*1e-6));p.x[i]=pt(x);q.x[i]=mk(std::max(l,x-e*U()),std::min(h,x+e*U()));}
   if(REG>=15){std::sort(p.x,p.x+3,[](J a,J b){return a.h<b.h;});GR{d x=p.x[i].h,e=4*std::pow(10.,-1.3-6*U());q.x[i]=mk(std::max(0.,x-e*U()),std::min(4.,x+e*U()));}}
   if(REG==3&&U()<.8){d c=p.x[1].h,a=A0*ih*(U()<.3?std::pow(10.,-6*U()):U()),tt=std::min(1.,a/std::max(c,1e-9)),e=tt*std::pow(10.,-1-5*U());p.x[0]=pt(tt);q.x[0]=mk(std::max(0.,tt-e*U()),std::min(1.,tt+e*U()));}
   T x[3];X=Ctx{true,true,true,false,false,0,{0,0,0}};GR X.w[i]=q.x[i].h+q.x[i].n;put(q,x);T r=ev(x);bool sk=X.skip,bd=X.bad;uint64_t f=X.fl;d mv=-INF;if(!sk&&!bd){X=Ctx{true,false,true,false,false,f,{0,0,0}};r=ev(x);X=Ctx{false,false,false,false,false,f,{0,0,0}};put(p,x);T z=ev(x);d sl=0;GR sl+=std::max(pr(mag(r.g[i]),(q.x[i].h+q.x[i].n)),0.);mv=-(z.s.n+r.n.n+sl);}
   X=Ctx{false,false,true,false,false,0,{0,0,0}};put(p,x);T z=ev(x);bool sp=X.skip,bp=X.bad;J a=full(r),c=full(z);printf("%d %a %a %a | %d %d %a %a | %d %d %a %a %a\n",REG,p.x[0].h,p.x[1].h,p.x[2].h,(int)sp,(int)bp,lo(c),c.h,(int)sk,(int)bd,lo(a),a.h,mv);}
  return 0;}
 // breadth-first pre-split for the thread pool
 auto t0=std::chrono::steady_clock::now();std::vector<std::pair<Box,int>> cur{{b,0}},nxt;long long c0[3]={0,0,0};d w0=INF;
 while(!cur.empty()&&cur.size()<4000){nxt.clear();for(auto&t:cur){c0[0]++;MAXD=std::max(MAXD,t.second);GR MINE[i]=std::min(MINE[i],t.first.x[i].h+t.first.x[i].n);d vl=0;int m=0;int r=test(t.first,vl,m);if(r==1){c0[1]++;w0=std::min(w0,vl);continue;}if(r==2){c0[2]++;continue;}Box p=t.first,q=t.first;d z=pickcut(-p.x[m].n,p.x[m].h,m);p.x[m].h=z;q.x[m].n=-z;nxt.push_back({p,t.second+1});nxt.push_back({q,t.second+1});}cur.swap(nxt);}

#ifdef COUNT
 OPS+=OPC;OPES+=OPE;OPLS+=OPL;OPC=OPE=OPL=0;
#endif
 NB=c0[0];OKC=c0[1];SKC=c0[2];WORST=w0;std::atomic<size_t> ix{0};std::vector<std::thread> th;for(int i=0;i<nt;i++)th.emplace_back(worker,&cur,&ix);for(auto&t:th)t.join();
 printf("region %d nodes %lld proved %lld outside %lld UNCLEARED %lld worst %.3g maxdepth %d minedge 2^%.1f seconds %.2f",REG,(long long)NB,(long long)OKC,(long long)SKC,(long long)FAILC,WORST,MAXD,std::log2(std::min(MINE[0],std::min(MINE[1],MINE[2]))),std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count());
 if(FAILC){printf(" first");GR printf(" [%.9g %.9g]",-FB.x[i].n,FB.x[i].h);}
#ifdef COUNT
 printf(" muldiv %lld elementary %lld onleaves %lld",(long long)OPS,(long long)OPES,(long long)OPLS);
#endif
 printf("\n");return FAILC?1:0;}
