// s3_gen_certs.cpp : searches small certificate trees with exactly the integer arithmetic of the checker.
// Certificate = prefix list of codes: 0/1/2 split that coordinate (at the next integer for side/angle coordinates that contain one, else at the midpoint) ; 3 box contains nothing to prove (illegal or covered by another chart) ;
//               4 plain interval bound >0 ; 5+fl+1024*fz mean-value bound >0 with the ridge modes fl (noise sites) and fz (noise of kind Z).
// usage: s3_gen_certs REGION [-j threads] [-la depth] [-o file] [-t]  | -const (print chart constants)
#include "s3_charts.h"
#include <thread>
#include <mutex>
#include <atomic>
#include <random>
#include <chrono>
#include <cstring>
static int NDM=0;static int LA=2,PRE=6;static std::atomic<long long> EV{0};
struct Res{int code;i64 v;int dim;double sl[3];}; // code <0 undecided
static void put(const Box&b,T*x){GR x[i]=var(b.x[i],i);}
static void ctx(bool grad,bool chkk,bool nv,unsigned fl,unsigned fz){X.grad=grad;X.chk=chkk;X.nv=nv;X.bad=X.skip=false;X.fl=fl;X.fz=fz;X.und=X.con=0;OVF=false;}
static bool skipQ(const Box&b){T x[3];ctx(false,true,true,0,0);put(b,x);ev(x);bool s=X.skip&&!OVF;X.chk=false;return s;}
static i64 naive(const Box&b){T x[3];ctx(false,false,true,0,0);put(b,x);T r=ev(x);if(X.bad||OVF)return -LIM;return full(r).l;}
// mean-value bound with the optimal centre  m=l+(h-l)*gh/(gh-gl)   (any point of the box is sound)
static i64 mvb(const Box&b,unsigned fl,unsigned fz,unsigned*und=0,double*sl=0){T x[3];ctx(true,false,false,fl,fz);put(b,x);T r=ev(x);if(und)*und=X.und;if(X.bad||OVF)return -LIM;
 T y[3];i64 s=0;GR{i64 l=b.x[i].l,h=b.x[i].h,gl=r.g[i].l,gh=r.g[i].h,m;if(gl>=0)m=l;else if(gh<=0)m=h;else m=l+df(mf(h-l,gh),gh-gl);y[i]=cst(pt(m));i64 t=std::max(gh>0?mc(gh,m-l):0,gl<0?mc(-gl,h-m):0);s+=t;if(sl)sl[i]=(double)(gh-gl)*(double)(h-l);}
 i64 n=r.hn?r.n.l:0;ctx(false,false,false,fl,fz);T z=ev(y);if(X.bad||OVF)return -LIM;return z.s.l+n-s;}
static bool tauSite(int k){return REG==7?k==8:REG<=2||REG==11||REG==12?k>=6&&k<=8:false;}
// und: ridge sites undecided somewhere on the box ; cf,cz: verified constants (tau slopes, side of 4 in chart 7)
static void detect(const Box&b,unsigned&und,unsigned&cf,unsigned&cz){und=cf=cz=0;for(int it=0;it<6;it++){T x[3];unsigned u0=und,f0=cf,z0=cz;unsigned nt=0;for(int k=0;k<12;k++)if(und>>k&1&&!tauSite(k))nt|=1u<<k;ctx(true,false,false,und|cf,nt|cz);put(b,x);ev(x);und|=X.und;cf|=X.con&0xffff;cz|=X.con>>16;und&=~cz;if(u0==und&&f0==cf&&z0==cz)break;}}
static Res test(const Box&b){EV++;Res R;R.code=-1;R.v=-LIM;R.dim=0;R.sl[0]=R.sl[1]=R.sl[2]=-1;
 if(REG==5){i64 o[2];if(clP(b.x[0].h,b.x[1].h,b.x[2].h,o)){R.code=4;R.v=std::min(o[0],o[1]);}return R;}if(REG==6){i64 o[1];if(clM(b.x[0].h,b.x[2].h,o)){R.code=4;R.v=o[0];}return R;}
 if(skipQ(b)){R.code=3;return R;}i64 v=naive(b);if(v>0){R.code=4;R.v=v;return R;}
 unsigned und,cf,cz;detect(b,und,cf,cz);double sl[3];i64 best=-LIM;unsigned bf=0,bz=0;auto tr=[&](unsigned f,unsigned z){z&=f;f|=cf;z|=cz;double s2[3]={-1,-1,-1};i64 w=mvb(b,f,z,0,s2);if(w>best){best=w;bf=f;bz=z;GR sl[i]=s2[i];}return w;};
 tr(0,0);if(best<=0&&und){tr(und,0);if(best<=0){unsigned nt=0;for(int k=0;k<12;k++)if(und>>k&1&&!tauSite(k))nt|=1u<<k;tr(und,nt);}for(int rd=0;rd<2&&best<=0;rd++){i64 b0=best;for(int k=0;k<12&&best<=0;k++)if(und>>k&1){unsigned m=1u<<k,f=bf&und,z=bz&und;tr(f^m,z);if(best<=0&&!tauSite(k))tr(f|m,z^m);}if(best==b0)break;}}
 R.v=std::max(v,best);if(best>0){R.code=5+bf+1024*bz;R.v=best;return R;}if(best>-LIM)GR R.sl[i]=sl[i];return R;}
static bool splitOK(const Box&b,int i){return b.x[i].h-b.x[i].l>=(1ll<<(B-20));}
static void cut(const Box&b,int i,Box&p,Box&q){p=q=b;i64 z=cutAt(b.x[i],NDM>>i&1);p.x[i].h=z;q.x[i].l=z;}
static double SCL[3]={1,1,1};
static int heur(const Box&b,const Res&r){ // default split direction
 double w[3];int d=0;GR{w[i]=(double)(b.x[i].h-b.x[i].l)*SCL[i];if(w[i]>w[d])d=i;}if(r.sl[0]<0)return d;int e=0;GR if(r.sl[i]>r.sl[e])e=i;return w[e]>.02*w[d]?e:d;}
typedef std::vector<int> Cert;
static std::atomic<long long> FAILC{0};static std::mutex MU;static Box FB;
// greedy tree; returns leaf count, aborts (returns >lim) when the count exceeds lim
static int greedy(const Box&b,const Res&r,int lim,int dep,Cert*out){if(r.code>=0){if(out)out->push_back(r.code);return 1;}if(lim<2)return lim+1;if(dep>60){FAILC++;std::lock_guard<std::mutex>g(MU);FB=b;return 1<<28;}
 int d=heur(b,r);Box p,q;cut(b,d,p,q);if(out)out->push_back(d);Res a=test(p);int n=greedy(p,a,lim-1,dep+1,out);if(n>=lim)return lim+1;Res c=test(q);int m=greedy(q,c,lim-n,dep+1,out);return n+m;}
// smallest tree with at most n leaves (exhaustive over split directions), n<=5
static bool small(const Box&b,const Res&r,int n,Cert&out){if(r.code>=0){out.push_back(r.code);return true;}if(n<2)return false;int h=heur(b,r);
 for(int k=0;k<3;k++){int d=k==0?h:(k<=h?k-1:k);if(!splitOK(b,d))continue;Box p,q;cut(b,d,p,q);Res a=test(p);if(a.code<0&&n<3)continue;Res c=test(q);if(a.code<0&&c.code<0&&n<4)continue;
  for(int i=1;i<n;i++){size_t s=out.size();out.push_back(d);if(small(p,a,i,out)&&small(q,c,n-i,out))return true;out.resize(s);}}
 return false;}
static int NL(const Cert&c){int n=0;for(int x:c)n+=x>=3;return n;}
static int SM=4,LAN=24;
static int pick(const Box&b,const Res&r,int dep){int h=heur(b,r),bd=h,bn=1<<29;for(int k=0;k<3;k++){int d=k==0?h:(k<=h?k-1:k);if(!splitOK(b,d))continue;Box p,q;cut(b,d,p,q);int n=greedy(p,test(p),bn,dep+1,0);if(n>=bn)continue;n+=greedy(q,test(q),bn-n,dep+1,0);if(n<bn){bn=n;bd=d;}}return bd;}
static Cert build(const Box&b,const Res&r,int dep){Cert c;if(r.code>=0){c.push_back(r.code);return c;}if(FAILC>10)return c;
 if(LA==0){greedy(b,r,1<<30,dep,&c);return c;}
 int g=greedy(b,r,LAN,dep,0);
 for(int n=2;n<=std::min(SM,g);n++)if(small(b,r,n,c))return c;
 if(g<=LAN){ // small enough: full recursion over all three directions, keep the best
  Cert best;int bn=1<<30;int h=heur(b,r);for(int k=0;k<3;k++){int d=k==0?h:(k<=h?k-1:k);if(!splitOK(b,d))continue;Box p,q;cut(b,d,p,q);Res a=test(p),e=test(q);if(k&&LA<2){}int ga=greedy(p,a,LAN,dep+1,0),gb=greedy(q,e,LAN,dep+1,0);if(ga+gb>g*1.0+(k?0:1<<20))continue;if(bn<(1<<30)&&ga+gb>g)continue;
    if(LA<3&&bn<(1<<30)&&ga+gb>=bn+LA)continue;Cert u=build(p,a,dep+1),v=build(q,e,dep+1);int n=NL(u)+NL(v);if(n<bn){bn=n;best.clear();best.push_back(d);best.insert(best.end(),u.begin(),u.end());best.insert(best.end(),v.begin(),v.end());}}
  return best;}
 // larger box: direction with the smallest pair of greedy trees
 int d=pick(b,r,dep);Box p,q;cut(b,d,p,q);Res a=test(p),e=test(q);c.push_back(d);Cert u=build(p,a,dep+1),v=build(q,e,dep+1);c.insert(c.end(),u.begin(),u.end());c.insert(c.end(),v.begin(),v.end());return c;}
struct Nd{Box b;Res r;int d,l,rr;Cert c;};
static void emit(const std::vector<Nd>&N,int i,Cert&o){if(N[i].d<0){o.insert(o.end(),N[i].c.begin(),N[i].c.end());return;}o.push_back(N[i].d);emit(N,N[i].l,o);emit(N,N[i].rr,o);}
static FILE*DUMP=0;
static void replay(const Box&b,const Cert&c,size_t&p,i64&w,long long*k,long long*cnt){int x=c[p++];if(x<3){Box l,r;cut(b,x,l,r);replay(l,c,p,w,k,cnt);replay(r,c,p,w,k,cnt);return;}
#ifdef COUNT
 long long s0=cIM,s1=cID,s2=cTB,s3=cIV,s4=cAD;
#endif
 bool ok=false;i64 dv=0;if(REG<=6&&REG>=5){Res r=test(b);ok=r.code==4;w=std::min(w,r.v);dv=r.v;k[1]++;}else if(x==3){ok=skipQ(b);k[0]++;}else{i64 v=x==4?naive(b):mvb(b,(x-5)&1023,(x-5)>>10);ok=v>0;dv=v;w=std::min(w,v);k[x==4?1:2]++;}
#ifdef COUNT
 int t=x==3?0:x==4?1:2;cnt[t*5]+=cIM-s0;cnt[t*5+1]+=cID-s1;cnt[t*5+2]+=cTB-s2;cnt[t*5+3]+=cIV-s3;cnt[t*5+4]+=cAD-s4;
#endif
 if(DUMP)fprintf(DUMP,"%lld\n",dv);if(!ok){FAILC++;FB=b;}}
static double val(i64 x){return (double)x/ONE;}
int main(int n,char**v){if(n<2)return 2;REG=atoi(v[1]);int nt=28;const char*of=0,*vf=0;bool tst=false;for(int i=2;i<n;i++){std::string s=v[i];auto nx=[&]{return atof(v[++i]);};if(s=="-j")nt=(int)nx();else if(s=="-la")LA=(int)nx();else if(s=="-pre")PRE=(int)nx();else if(s=="-sm")SM=(int)nx();else if(s=="-lan")LAN=(int)nx();else if(s=="-o")of=v[++i];else if(s=="-t")tst=true;else if(s=="-verify")vf=v[++i];else if(s=="-dump")DUMP=fopen(v[++i],"w");
  else if(s=="-a0")A0=(i64)(nx()*ONE);else if(s=="-ac")AC=(i64)(nx()*ONE);else if(s=="-a7")A7=(i64)(nx()*ONE);else if(s=="-w0")W0=(i64)(nx()*ONE);else if(s=="-w1")W1=(i64)(nx()*ONE);else if(s=="-r0")R0=(i64)(nx()*ONE);else if(s=="-s0")S0=(i64)(nx()*ONE);else if(s=="-q0")Q0=(i64)(nx()*ONE);else if(s=="-xf")XF=(i64)(nx()*ONE);else if(s=="-al")AL=(i64)(nx()*ONE);else if(s=="-amx")AMX=(i64)(nx()*ONE);else if(s=="-alo")ALO=(i64)(nx()*ONE);else if(s=="-tau")TAU=(i64)(nx()*ONE);else {printf("bad option\n");return 2;}}
 NDM=nodeMask(REG);if(REG==1||REG==3)SCL[1]=.3;if(REG==2)SCL[0]=.3;if(REG==7)SCL[2]=.3;Box b=domain(REG);auto t0=std::chrono::steady_clock::now();
 if(tst){ // random points / small boxes for the external 60-digit audit
  std::mt19937_64 g(REG*1000+7);auto U=[&]{return (double)(g()>>11)*0x1p-53;};auto rd=[&](double x){return (i64)std::floor(x);};
  for(int it=0;it<6000;it++){Box p,q;GR{double l=(double)b.x[i].l,h=(double)b.x[i].h,y=U()<.3?l+(h-l)*std::pow(10.,-5*U()):(U()<.15?h-(h-l)*std::pow(10.,-5*U()):l+(h-l)*U()),e=(h-l)*std::pow(10.,-1-4*U());if(U()<.1)y=std::min(h,std::max(l,(std::floor(y/ONE)+(U()-.5)*1e-5)*ONE));
     i64 c=std::min(b.x[i].h,std::max(b.x[i].l,rd(y)));p.x[i]=pt(c);q.x[i]=J{std::max(b.x[i].l,rd(y-e*U())),std::min(b.x[i].h,rd(y+e*U())+1)};q.x[i].l=std::min(q.x[i].l,c);q.x[i].h=std::max(q.x[i].h,c);}
   if(REG>=15){std::sort(p.x,p.x+3,[](J a,J b){return a.h<b.h;});GR{double e=2*ONE*std::pow(10.,-1.3-5*U());q.x[i]=J{std::max(b.x[i].l,p.x[i].l-rd(e*U())),std::min(b.x[i].h,p.x[i].l+rd(e*U()))};if(p.x[i].l<q.x[i].l)q.x[i].l=p.x[i].l;if(p.x[i].l>q.x[i].h)q.x[i].h=p.x[i].l;}}
   if(REG==3&&U()<.8){double c=(double)p.x[1].h,a=(double)A0*(U()<.3?std::pow(10.,-5*U()):U()),tt=std::min(1.,a/std::max(c,1.)),e=tt*std::pow(10.,-1-4*U());p.x[0]=pt(rd(tt*ONE));q.x[0]=J{std::max(0ll,rd((tt-e*U())*ONE)),std::min(ONE,rd((tt+e*U())*ONE)+1)};}
   bool sp=skipQ(p),sb=skipQ(q);T x[3];ctx(false,false,true,0,0);put(p,x);T z=ev(x);bool bp=X.bad||OVF;J a=full(z);ctx(false,false,true,0,0);put(q,x);z=ev(x);bool bb=X.bad||OVF;J c=full(z);
   unsigned und,cf,cz,nt=0;detect(q,und,cf,cz);for(int k=0;k<12;k++)if(und>>k&1&&!tauSite(k))nt|=1u<<k;unsigned r1=und&(unsigned)g(),r2=r1&nt&(unsigned)g();i64 m1=mvb(q,cf,cz),m2=mvb(q,und|cf,cz),m3=mvb(q,und|cf,nt|cz),m4=mvb(q,r1|cf,r2|cz);
   printf("%d %lld %lld %lld | %d %d %lld %lld | %d %d %lld %lld | %lld %lld %lld %lld | %lld %lld %lld %lld %lld %lld\n",REG,p.x[0].h,p.x[1].h,p.x[2].h,(int)sp,(int)bp,a.l,a.h,(int)sb,(int)bb,c.l,c.h,m1,m2,m3,m4,q.x[0].l,q.x[0].h,q.x[1].l,q.x[1].h,q.x[2].l,q.x[2].h);}
  return 0;}
 if(vf){ // replay an existing certificate file (bounds, operation counts)
  FILE*f=fopen(vf,"rb");if(!f)return 2;std::string s;char bu[65536];size_t m;while((m=fread(bu,1,sizeof bu,f))>0)s.append(bu,m);fclose(f);const char*q=strstr(s.c_str(),"\"tree\":[");if(!q)return 2;q+=8;Cert c;while(*q&&*q!=']'){c.push_back((int)strtol(q,(char**)&q,10));if(*q==',')q++;}
  size_t p=0;i64 w=LIM;long long k[3]={0,0,0},cnt[15]={0};replay(b,c,p,w,k,cnt);printf("region %2d leaves %d outside %lld interval %lld mean-value %lld uncleared %lld",REG,NL(c),k[0],k[1],k[2],(long long)FAILC);
#ifdef COUNT
  printf(" counts");for(int t=0;t<15;t++)printf(" %lld",cnt[t]);
#endif
  printf("\n");if(DUMP)fclose(DUMP);return FAILC||p!=c.size();}
 // pre-split of the largest boxes (parallel over the frontier), then workers
 std::vector<Nd> N;N.push_back(Nd{b,test(b),-1,0,0,{}});for(int lev=0;lev<(LA>0?PRE:9);lev++){std::vector<int> fr;for(int i=0;i<(int)N.size();i++)if(N[i].d<0&&N[i].r.code<0)fr.push_back(i);if(fr.empty())break;std::vector<int> dd(fr.size());std::atomic<size_t> jx{0};std::vector<std::thread> tt;
  for(int t=0;t<std::min(nt,(int)fr.size());t++)tt.emplace_back([&]{for(;;){size_t i=jx++;if(i>=fr.size())break;dd[i]=LA>0?pick(N[fr[i]].b,N[fr[i]].r,0):heur(N[fr[i]].b,N[fr[i]].r);}});for(auto&t:tt)t.join();
  for(size_t i=0;i<fr.size();i++){Nd p,q;int f=fr[i];cut(N[f].b,dd[i],p.b,q.b);p.r=test(p.b);q.r=test(q.b);p.d=q.d=-1;N[f].d=dd[i];N[f].l=(int)N.size();N[f].rr=(int)N.size()+1;N.push_back(p);N.push_back(q);}}
 std::vector<int> tk;for(int i=0;i<(int)N.size();i++)if(N[i].d<0)tk.push_back(i);std::atomic<size_t> ix{0};std::vector<std::thread> th;for(int t=0;t<nt;t++)th.emplace_back([&]{for(;;){size_t i=ix++;if(i>=tk.size())break;Nd&d=N[tk[i]];d.c=build(d.b,d.r,0);}});for(auto&t:th)t.join();
 Cert c;emit(N,0,c);double sec=std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count();
 if(FAILC){printf("region %2d FAILED %lld near",REG,(long long)FAILC);GR printf(" [%.7f %.7f]",val(FB.x[i].l),val(FB.x[i].h));printf("\n");return 1;}
 size_t p=0;i64 w=LIM;long long k[3]={0,0,0},cnt[15]={0};OVF=false;replay(b,c,p,w,k,cnt);if(p!=c.size()||FAILC){printf("replay failed\n");return 1;}
 printf("region %2d leaves %d (outside %lld interval %lld mean-value %lld) worst %.4g evals %lld sec %.1f",REG,NL(c),k[0],k[1],k[2],val(w),(long long)EV,sec);
#ifdef COUNT
 long long tot=0;for(int t=0;t<3;t++){printf(" | kind%d",t);for(int j=0;j<5;j++)printf(" %.0f",k[t]?(double)cnt[t*5+j]/k[t]:0.);}
#endif
 printf("\n");if(of){FILE*f=fopen(of,"w");fprintf(f,"{\"region\":%d,\"B\":%d,\"domain\":[",REG,B);GR fprintf(f,"%s[%lld,%lld]",i?",":"",b.x[i].l,b.x[i].h);fprintf(f,"],\"node_mask\":%d,\"leaves\":%d,\"tree\":[",NDM,NL(c));for(size_t i=0;i<c.size();i++)fprintf(f,"%s%d",i?",":"",c[i]);fprintf(f,"]}\n");fclose(f);}
 return 0;}
