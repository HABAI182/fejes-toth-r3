// s6_cgen.cpp : searches small certificate trees with exactly the integer arithmetic of src/s6_int_mirror_verify.py  (derived from s3_gen_certs.cpp).
// Certificate = prefix list of codes.  0/1/2 split that coordinate (next integer for side/angle coordinates that contain one, else midpoint) ; 3 nothing to prove on the box ; 4 plain interval bound > 0 ;
//   5+cc+125(mo+2(lam+8(sel+2(fl+1024 fz)))) centred bound > 0: centre digits cc, product order mo, multiplier 125*2^lam (lam=0: none) of constraint sel, ridge modes fl, fz ;
// usage: s6_cgen REGION [-j threads] [-la 0|1] [-o file] [-t] [-verify file [-dump file]]
#include "s6_ccharts.h"
#include <thread>
#include <mutex>
#include <atomic>
#include <random>
#include <chrono>
#include <cstring>
static int NDM=0;static int LA=1,PRE=6;static std::atomic<long long> EV{0};
struct Res{bool ok;i64 code,v;double sl[3];};
static void put(const Box&b,T*x){GR x[i]=var(b.x[i],i,0);}
static void ctx(bool grad,bool chkk,bool nv,unsigned fl,unsigned fz){X.grad=grad;X.ctr=false;X.mo=false;X.mo=false;X.chk=chkk;X.nv=nv;X.bad=X.skip=false;X.fl=fl;X.fz=fz;X.und=X.con=0;OVF=false;}
static bool skipQ(const Box&b){T x[3];ctx(false,true,true,0,0);put(b,x);ev(x);bool s=X.skip&&!OVF;X.chk=false;return s;}
static i64 naive(const Box&b){T x[3];ctx(false,false,true,0,0);put(b,x);T r=ev(x);if(X.bad||OVF)return -LIM;return full(r).l;}
static const int NLAM=7;static i64 LAMV(int k){return 125ll<<k;}
// legal points of an exterior box satisfy a<=b<=c (type +: c<=a+b ; type -: a+b+c>=8): the mean-value bounds only have to hold on the clipped box
static bool clip(Box&b){
 if(REG==3||REG==14){J&t=b.x[0],&c=b.x[1];if(c.l>0)t.h=std::min(t.h,dc(A0,c.l));if(t.l>0)c.h=std::min(c.h,dc(A0,t.l));return t.l<=t.h&&c.l<=c.h;} // a=t c<=A0
 if(REG==1||REG==12){if(mc(b.x[0].h,b.x[1].h)<=A0)b.x[2].h=std::min(b.x[2].h,W1);return b.x[2].l<=b.x[2].h;}                                   // a<=A0 -> w<=W1
 if(REG==2||REG==11){if(b.x[0].h<=A0)b.x[2].h=std::min(b.x[2].h,W1);else if(b.x[2].l>=W1)b.x[0].l=std::max(b.x[0].l,A0);return b.x[2].l<=b.x[2].h&&b.x[0].l<=b.x[0].h;}
 if(REG<15)return true;J&a=b.x[0],&m=b.x[1],&c=b.x[2];for(int it=0;it<2;it++){m.l=std::max(m.l,a.l);c.l=std::max(c.l,m.l);m.h=std::min(m.h,c.h);a.h=std::min(a.h,m.h);
  if(REG==15){c.h=std::min(c.h,a.h+m.h);m.l=std::max(m.l,c.l-a.h);a.l=std::max(a.l,c.l-m.h);}else{a.l=std::max(a.l,8*ONE-m.h-c.h);m.l=std::max(m.l,8*ONE-a.h-c.h);c.l=std::max(c.l,8*ONE-a.h-m.h);}}return a.l<=a.h&&m.l<=m.h&&c.l<=c.h;}
// ---- centred bound: one pass.  centre c_i=l+(h-l)*f_i/4 ; cc=f0+5 f1+25 f2 ; opt: the best centre for the slopes found
static i64 cenb(const Box&b,unsigned fl,unsigned fz,int cc,bool mo=false,int*opt=0,double*sl=0){T x[3];ctx(true,false,false,fl,fz);X.ctr=true;X.mo=mo;i64 c[3];int q=cc;GR{c[i]=b.x[i].l+((b.x[i].h-b.x[i].l)*(q%5)>>2);q/=5;x[i]=var(b.x[i],i,c[i]);}T r=ev(x);X.ctr=X.mo=false;if(X.bad||OVF)return -LIM;i64 s=0;int o=0,m=1;
 GR{J g=r.g[i];i64 l=b.x[i].l,h=b.x[i].h;s+=std::max(g.h>0?mc(g.h,c[i]-l):0,g.l<0?mc(-g.l,h-c[i]):0);int f=g.l>=0?0:g.h<=0?4:(int)std::floor(4.*(double)g.h/((double)g.h-(double)g.l)+.5);o+=m*f;m*=5;if(sl)sl[i]=(double)(g.h-g.l)*(double)(h-l);}if(opt)*opt=o;return r.z.l+(r.hn?r.n.l:0)-s;}
static int CIT=3,HC=1,MOM=2;
struct Try{i64 v;int cc;bool mo;};
static Try cenq(const Box&b,unsigned fl,unsigned fz,double*sl){Try B{-LIM,62,false};for(int mo=0;mo<MOM&&B.v<=0;mo++){int c=62,o;double s2[3];i64 v=cenb(b,fl,fz,c,mo,&o,s2);if(v>B.v){B=Try{v,c,(bool)mo};if(sl)GR sl[i]=s2[i];}for(int it=0;it<CIT&&B.v<=0&&v>-LIM&&o!=c;it++){c=o;v=cenb(b,fl,fz,c,mo,&o,s2);if(v>B.v){B=Try{v,c,(bool)mo};if(sl)GR sl[i]=s2[i];}}}return B;}
static bool tauSite(int k){return REG==7?k==8:REG<=2||REG==11||REG==12?k>=6&&k<=8:false;}
// und: ridge sites undecided somewhere on the box ; cf,cz: verified constants (tau slopes, side of 4 in chart 7)
static void detect(const Box&b,unsigned&und,unsigned&cf,unsigned&cz){und=cf=cz=0;for(int it=0;it<6;it++){T x[3];unsigned u0=und,f0=cf,z0=cz;unsigned nt=0;for(int k=0;k<12;k++)if(und>>k&1&&!tauSite(k))nt|=1u<<k;ctx(true,false,false,und|cf,nt|cz);put(b,x);ev(x);und|=X.und;cf|=X.con&0xffff;cz|=X.con>>16;und&=~cz;if(u0==und&&f0==cf&&z0==cz)break;}}
static i64 code(unsigned fl,unsigned fz,const Try&t,int lam,int sel){return 5+t.cc+125*((i64)t.mo+2*(lam+8*(sel+2*(fl+1024ll*fz))));}
static Res test(const Box&b0){EV++;Res R;R.ok=false;R.code=0;R.v=-LIM;R.sl[0]=-1;R.sl[1]=R.sl[2]=-1;auto win=[&](i64 c,i64 v){R.ok=true;R.code=c;R.v=v;return R;};
 if(REG==5){i64 o[2];if(clP(b0.x[0].h,b0.x[1].h,b0.x[2].h,o))return win(4,std::min(o[0],o[1]));return R;}if(REG==6){i64 o[1];if(clM(b0.x[0].h,b0.x[2].h,o))return win(4,o[0]);return R;}
 if(skipQ(b0))return win(3,0);i64 v=naive(b0);if(v>0)return win(4,v);
 Box b=b0;if(!clip(b))b=b0;unsigned und,cf,cz,nt=0;detect(b,und,cf,cz);for(int k=0;k<12;k++)if(und>>k&1&&!tauSite(k))nt|=1u<<k;unsigned tu=und&~nt;
 Try best{-LIM,62,false};unsigned bf=0,bz=0;int bl=0,be=0;
 auto tr=[&](unsigned f,unsigned z,int lk,int e){f&=und;z&=f;LAMK=lk?LAMV(lk):0;LAMS=e;double sl[3]={-1,-1,-1};Try t=cenq(b,f|cf,z|cz,sl);LAMK=0;LAMS=0;if(t.v>best.v){best=t;bf=f;bz=z;bl=lk;be=e;GR R.sl[i]=sl[i];}return t.v;};
#define NO (best.v<=0)
 tr(0,0,0,0);if(NO&&und){tr(nt,nt,0,0);if(tu&&NO){tr(tu,0,0,0);if(nt&&NO)tr(und,nt,0,0);}if(NO&&nt)tr(und,0,0,0);
  for(int rd=0;rd<2&&NO&&best.v>-LIM;rd++){i64 v0=best.v;for(int k=0;k<12&&NO;k++)if(und>>k&1){unsigned m=1u<<k,f=bf,z=bz;tr(f^m,z,0,0);if(NO&&!tauSite(k))tr(f|m,z^m,0,0);}if(best.v==v0)break;}}
 if(NO){bool ok=best.v>-LIM;unsigned f0=ok?bf:und,z0=ok?bz:nt;for(int e=0;e<(REG==16?2:1)&&NO;e++){LAMS=e;LAMK=0;GLO=0;GHI=0;cenb(b,f0|cf,z0|cz,62);LAMS=0;if(GLO>=0)continue;
   i64 last=-LIM;for(int k=1;k<=NLAM&&NO;k++){i64 w=-LIM;for(int q=0;q<3&&NO;q++){unsigned f=q==0?f0:q==1?0:und,z=q==0?z0:q==1?0:nt;if(q&&f==f0&&z==z0)continue;w=std::max(w,tr(f,z,k,e));}if(w<last&&last>-LIM)break;last=w;}}}
 if(NO&&HC&&best.v>-LIM){LAMK=bl?LAMV(bl):0;LAMS=be;bool go=true;while(go&&NO){go=false;int c0=best.cc;for(int i=0,m=1;i<3&&NO;i++,m*=5)for(int d=-1;d<2&&NO;d+=2){int f=c0/m%5+d;if(f<0||f>4||b.x[i].l==b.x[i].h)continue;i64 w=cenb(b,bf|cf,bz|cz,c0+d*m,best.mo);if(w>best.v){best.v=w;best.cc=c0+d*m;go=true;}}}LAMK=0;LAMS=0;}
 if(best.v>0)return win(code(bf|cf,bz|cz,best,bl,be),best.v);R.v=std::max(v,best.v);return R;}
static bool splitOK(const Box&b,int i){return b.x[i].h-b.x[i].l>=(1ll<<(B-20));}
static void cut(const Box&b,int i,Box&p,Box&q){p=q=b;i64 z=cutAt(b.x[i],NDM>>i&1);p.x[i].h=z;q.x[i].l=z;}
static double SCL[3]={1,1,1};
static int heur(const Box&b,const Res&r){double w[3];int d=0;GR{w[i]=(double)(b.x[i].h-b.x[i].l)*SCL[i];if(w[i]>w[d])d=i;}if(r.sl[0]<0)return d;int e=0;GR if(r.sl[i]>r.sl[e])e=i;return w[e]>.02*w[d]?e:d;}
typedef std::vector<i64> Cert;static std::atomic<long long> FAILC{0};static std::mutex MU;static Box FB;
// cost of a node, in units of about 50 integer multiplications
static int cost(i64 c,const Box&b){if(c==3)return 1;if(c==4)return 3;int d=0;GR d+=b.x[i].l<b.x[i].h;return d==3?12:d==2?10:d==1?8:4;}
static const int INF=1<<28;
static int greedy(const Box&b,const Res&r,int lim,int dep){if(r.ok){return cost(r.code,b);}if(lim<2)return INF;if(dep>45)return INF;
 int d=heur(b,r);if(!splitOK(b,d))return INF;Box p,q;cut(b,d,p,q);int n=greedy(p,test(p),lim-1,dep+1);if(n<lim){int m=greedy(q,test(q),lim-n,dep+1);n=n+m;}if(n>INF)n=INF;return n;}
// choice at an undecided box: the direction with the cheapest pair of greedy trees
static int pick(const Box&b,const Res&r,int dep){int h=heur(b,r),bd=h,bn=INF;for(int k=0;k<3;k++){int d=k==0?h:(k<=h?k-1:k);if(!splitOK(b,d))continue;Box p,q;cut(b,d,p,q);int n=greedy(p,test(p),bn,dep+1);if(n>=bn)continue;n+=greedy(q,test(q),bn-n,dep+1);if(n<bn){bn=n;bd=d;}}return bn>=INF?-1:bd;}
static void build(const Box&b,const Res&r,int dep,Cert&c){if(r.ok){c.push_back(r.code);return;}if(FAILC)return;int d=LA==0?heur(b,r):pick(b,r,dep);
 if(d<0||dep>50){FAILC++;std::lock_guard<std::mutex>g(MU);FB=b;return;}Box p,q;cut(b,d,p,q);c.push_back(d);build(p,test(p),dep+1,c);build(q,test(q),dep+1,c);}
static int NL(const Cert&c){int n=0;for(i64 x:c)n+=x>=3;return n;}
struct Nd{Box b;Res r;int d,l,rr;Cert c;};
static void emit(const std::vector<Nd>&N,int i,Cert&o){if(N[i].d<0){o.insert(o.end(),N[i].c.begin(),N[i].c.end());return;}o.push_back(N[i].d);emit(N,N[i].l,o);emit(N,N[i].rr,o);}
static FILE*DUMP=0;static bool BOXES=false;static long long NLG=0;
// kinds: 0 outside, 1 interval, 2 centred
static void replay(const Box&b,const Cert&c,size_t&p,i64&w,long long*k,long long*cnt){if(p>=c.size()){FAILC++;return;}i64 x=c[p++];if(x<0){FAILC++;return;}if(x<3){Box l,r;cut(b,(int)x,l,r);replay(l,c,p,w,k,cnt);replay(r,c,p,w,k,cnt);return;}
#ifdef COUNT
 long long s0=cIM,s1=cID,s2=cTB,s3=cIV,s4=cAD;
#endif
 bool ok=false;i64 v=0;int t;Box bc=b;if(x>4&&!clip(bc))bc=b;
 if(REG==5||REG==6){Res r=test(b);ok=r.ok&&x==4;v=r.v;t=1;}
 else if(x==3){ok=skipQ(b);t=0;v=!ok;}
 else if(x==4){v=naive(b);ok=v>0;t=1;}
 else{i64 y=x-5;int cc=(int)(y%125);y/=125;bool mo=y&1;int lam=(int)(y>>1&7),sel=(int)(y>>4&1);unsigned fl=(unsigned)(y>>5&1023),fz=(unsigned)(y>>15);if(lam)NLG++;{LAMK=lam?LAMV(lam):0;LAMS=sel;v=cenb(bc,fl,fz,cc,mo);LAMK=0;LAMS=0;ok=v>0;}t=2;}
 k[t]++;if(t==1||t==2)w=std::min(w,v);
#ifdef COUNT
 cnt[t*5]+=cIM-s0;cnt[t*5+1]+=cID-s1;cnt[t*5+2]+=cTB-s2;cnt[t*5+3]+=cIV-s3;cnt[t*5+4]+=cAD-s4;
#endif
 if(DUMP){if(BOXES){fprintf(DUMP,"%lld",x);GR fprintf(DUMP," %lld %lld",b.x[i].l,b.x[i].h);fprintf(DUMP,"\n");}else fprintf(DUMP,"%lld\n",v);}if(!ok){FAILC++;FB=b;}}
static double val(i64 x){return (double)x/ONE;}
int main(int n,char**v){if(n<2)return 2;REG=atoi(v[1]);int nt=28;const char*of=0,*vf=0;bool tst=false;for(int i=2;i<n;i++){std::string s=v[i];auto nx=[&]{return atof(v[++i]);};if(s=="-j")nt=(int)nx();else if(s=="-la")LA=(int)nx();else if(s=="-mom")MOM=(int)nx();else if(s=="-boxes")BOXES=true;else if(s=="-pre")PRE=(int)nx();else if(s=="-o")of=v[++i];else if(s=="-t")tst=true;else if(s=="-verify")vf=v[++i];else if(s=="-dump")DUMP=fopen(v[++i],"w");
  else if(s=="-blo")BLO=(i64)(nx()*ONE);else if(s=="-a0")A0=(i64)(nx()*ONE);else if(s=="-ac")AC=(i64)(nx()*ONE);else if(s=="-a7")A7=(i64)(nx()*ONE);else if(s=="-w0")W0=(i64)(nx()*ONE);else if(s=="-w1")W1=(i64)(nx()*ONE);else if(s=="-r0")R0=(i64)(nx()*ONE);else if(s=="-s0")S0=(i64)(nx()*ONE);else if(s=="-q0")Q0=(i64)(nx()*ONE);else if(s=="-xf")XF=(i64)(nx()*ONE);else if(s=="-al")AL=(i64)(nx()*ONE);else if(s=="-amx")AMX=(i64)(nx()*ONE);else if(s=="-alo")ALO=(i64)(nx()*ONE);else if(s=="-tau")TAU=(i64)(nx()*ONE);else {printf("bad option\n");return 2;}}
 NDM=nodeMask(REG);if(REG==1||REG==3)SCL[1]=.3;if(REG==2)SCL[0]=.3;if(REG==7)SCL[2]=.3;Box b=domain(REG);auto t0=std::chrono::steady_clock::now();
 if(tst){ // random points / small boxes for the external 60-digit audit
  std::mt19937_64 g(REG*1000+7);auto U=[&]{return (double)(g()>>11)*0x1p-53;};auto rd=[&](double x){return (i64)std::floor(x);};
  for(int it=0;it<6000;it++){Box p,q;GR{double l=(double)b.x[i].l,h=(double)b.x[i].h,y=U()<.3?l+(h-l)*std::pow(10.,-5*U()):(U()<.15?h-(h-l)*std::pow(10.,-5*U()):l+(h-l)*U()),e=(h-l)*std::pow(10.,-1-4*U());if(U()<.1)y=std::min(h,std::max(l,(std::floor(y/ONE)+(U()-.5)*1e-5)*ONE));
     i64 c=std::min(b.x[i].h,std::max(b.x[i].l,rd(y)));p.x[i]=pt(c);q.x[i]=J{std::max(b.x[i].l,rd(y-e*U())),std::min(b.x[i].h,rd(y+e*U())+1)};q.x[i].l=std::min(q.x[i].l,c);q.x[i].h=std::max(q.x[i].h,c);}
   if(REG>=15){std::sort(p.x,p.x+3,[](J a,J b){return a.h<b.h;});GR{double e=2*ONE*std::pow(10.,-1.3-5*U());q.x[i]=J{std::max(b.x[i].l,p.x[i].l-rd(e*U())),std::min(b.x[i].h,p.x[i].l+rd(e*U()))};if(p.x[i].l<q.x[i].l)q.x[i].l=p.x[i].l;if(p.x[i].l>q.x[i].h)q.x[i].h=p.x[i].l;}}
   if(REG==3&&U()<.8){double c=(double)p.x[1].h,a=(double)A0*(U()<.3?std::pow(10.,-5*U()):U()),tt=std::min(1.,a/std::max(c,1.)),e=tt*std::pow(10.,-1-4*U());p.x[0]=pt(rd(tt*ONE));q.x[0]=J{std::max(0ll,rd((tt-e*U())*ONE)),std::min(ONE,rd((tt+e*U())*ONE)+1)};}
   bool sp=skipQ(p),sb=skipQ(q);T x[3];ctx(false,false,true,0,0);put(p,x);T z=ev(x);bool bp=X.bad||OVF;J a=full(z);ctx(false,false,true,0,0);put(q,x);z=ev(x);bool bb=X.bad||OVF;J c=full(z);
   unsigned und,cf,cz,nt=0;detect(q,und,cf,cz);for(int k=0;k<12;k++)if(und>>k&1&&!tauSite(k))nt|=1u<<k;unsigned r1=und&(unsigned)g(),r2=r1&nt&(unsigned)g();i64 m1=cenb(q,cf,cz,(int)(g()%125),g()&1),m2=cenb(q,und|cf,cz,(int)(g()%125),g()&1),m3=cenb(q,und|cf,nt|cz,(int)(g()%125),g()&1),m4=cenb(q,r1|cf,r2|cz,(int)(g()%125),g()&1);
   printf("%d %lld %lld %lld | %d %d %lld %lld | %d %d %lld %lld | %lld %lld %lld %lld | %lld %lld %lld %lld %lld %lld\n",REG,p.x[0].h,p.x[1].h,p.x[2].h,(int)sp,(int)bp,a.l,a.h,(int)sb,(int)bb,c.l,c.h,m1,m2,m3,m4,q.x[0].l,q.x[0].h,q.x[1].l,q.x[1].h,q.x[2].l,q.x[2].h);}
  return 0;}
 if(vf){ // replay an existing certificate file (bounds, operation counts)
  FILE*f=fopen(vf,"rb");if(!f)return 2;std::string s;char bu[65536];size_t m;while((m=fread(bu,1,sizeof bu,f))>0)s.append(bu,m);fclose(f);const char*q=strstr(s.c_str(),"\"tree\":[");if(!q)return 2;q+=8;Cert c;while(*q&&*q!=']'){c.push_back(strtoll(q,(char**)&q,10));if(*q==',')q++;}
  size_t p=0;i64 w=LIM;long long k[3]={0,0,0},cnt[15]={0};replay(b,c,p,w,k,cnt);printf("region %2d leaves %d outside %lld interval %lld centred %lld uncleared %lld",REG,NL(c),k[0],k[1],k[2],(long long)FAILC);
#ifdef COUNT
  printf(" counts");for(int t=0;t<15;t++)printf(" %lld",cnt[t]);
#endif
  printf("\n");if(DUMP)fclose(DUMP);return FAILC||p!=c.size();}
 // pre-split of the largest boxes (parallel over the frontier), then workers
 std::vector<Nd> N;N.push_back(Nd{b,test(b),-1,0,0,{}});for(int lev=0;lev<(LA>0?PRE:9);lev++){std::vector<int> fr;for(int i=0;i<(int)N.size();i++)if(N[i].d<0&&!N[i].r.ok)fr.push_back(i);if(fr.empty())break;std::vector<int> dd(fr.size());std::atomic<size_t> jx{0};std::vector<std::thread> tt;
  for(int t=0;t<std::min(nt,(int)fr.size());t++)tt.emplace_back([&]{for(;;){size_t i=jx++;if(i>=fr.size())break;dd[i]=LA>0?pick(N[fr[i]].b,N[fr[i]].r,0):heur(N[fr[i]].b,N[fr[i]].r);if(dd[i]<0)dd[i]=heur(N[fr[i]].b,N[fr[i]].r);}});for(auto&t:tt)t.join();
  for(size_t i=0;i<fr.size();i++){int f=fr[i];N[f].d=dd[i];N[f].l=(int)N.size();N[f].rr=(int)N.size()+1;Box p,q;cut(N[f].b,dd[i],p,q);N.push_back(Nd{p,test(p),-1,0,0,{}});N.push_back(Nd{q,test(q),-1,0,0,{}});}}
 std::vector<int> tk;for(int i=0;i<(int)N.size();i++)if(N[i].d<0)tk.push_back(i);std::atomic<size_t> ix{0};std::vector<std::thread> th;for(int t=0;t<nt;t++)th.emplace_back([&]{for(;;){size_t i=ix++;if(i>=tk.size())break;Nd&d=N[tk[i]];build(d.b,d.r,0,d.c);}});for(auto&t:th)t.join();
 Cert c;emit(N,0,c);double sec=std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count();
 if(FAILC){printf("region %2d FAILED %lld near",REG,(long long)FAILC);GR printf(" [%.7f %.7f]",val(FB.x[i].l),val(FB.x[i].h));printf("\n");return 1;}
 size_t p=0;i64 w=LIM;long long k[3]={0,0,0},cnt[15]={0};OVF=false;replay(b,c,p,w,k,cnt);if(p!=c.size()||FAILC){printf("replay failed\n");return 1;}
 printf("region %2d leaves %d (outside %lld interval %lld centred %lld [multiplier %lld]) worst %.4g evals %lld sec %.1f",REG,NL(c),k[0],k[1],k[2],NLG,val(w),(long long)EV,sec);
#ifdef COUNT
 long long tot=0;printf(" | Mmul %.3f",(cnt[0]+cnt[5]+cnt[10])/1e6);for(int t=0;t<3;t++){printf(" | kind%d",t);for(int j=0;j<5;j++)printf(" %.0f",k[t]?(double)cnt[t*5+j]/k[t]:0.);}
#endif
 printf("\n");if(of){FILE*f=fopen(of,"w");fprintf(f,"{\"region\":%d,\"B\":%d,\"domain\":[",REG,B);GR fprintf(f,"%s[%lld,%lld]",i?",":"",b.x[i].l,b.x[i].h);fprintf(f,"],\"node_mask\":%d,\"leaves\":%d,\"tree\":[",NDM,NL(c));for(size_t i=0;i<c.size();i++)fprintf(f,"%s%lld",i?",":"",c[i]);fprintf(f,"]}\n");fclose(f);}
 return 0;}
