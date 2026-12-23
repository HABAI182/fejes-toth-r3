#include <array>
#define main main_gen
#include "s3_gen_certs.cpp"
#undef main
// on parents of mean-value leaves: ratio (slope enclosure width)/(range of gradient over sampled points), loss split
int main(int n,char**v){REG=atoi(v[1]);NDM=nodeMask(REG);std::vector<std::pair<Box,Res>> st;Box b0=domain(REG);st.push_back({b0,test(b0)});std::mt19937_64 g(5);auto U=[&]{return (double)(g()>>11)*0x1p-53;};
 double A[3]={0,0,0},E[3]={0,0,0},tot=0,noi=0,tl=0,cv=0;int cnt=0,multi=0;std::vector<Box> P;while(!st.empty()){auto[b,r]=st.back();st.pop_back();if(r.code>=0)continue;int d=heur(b,r);Box p,q;cut(b,d,p,q);Res x=test(p),y=test(q);if(x.code>=5&&y.code>=5)P.push_back(b);st.push_back({p,x});st.push_back({q,y});}
 for(int it=0;it<1500;it++){Box b=P[(size_t)(U()*P.size())];unsigned und=0;for(int k=0;k<3;k++){T x[3];ctx(true,false,false,und,und);put(b,x);ev(x);und|=X.und;}T x[3];ctx(true,false,false,und,und);put(b,x);T r=ev(x);if(X.bad||OVF)continue;double lo[3]={1e99,1e99,1e99},hi[3]={-1e99,-1e99,-1e99},mv=1e99;int ok=0;
  for(int s=0;s<60;s++){Box p;GR p.x[i]=pt(b.x[i].l+(i64)(U()*(double)(b.x[i].h-b.x[i].l)));put(p,x);ctx(true,false,false,und,und);GR x[i].g[i]=pt(ONE),x[i].gm=1<<i;T z=ev(x);if(X.bad||OVF)continue;ok++;mv=std::min(mv,val(full(z).l));GR{lo[i]=std::min(lo[i],val(z.g[i].l));hi[i]=std::max(hi[i],val(z.g[i].h));}}
  if(ok<40)continue;cnt++;multi+=und!=0;noi+=r.hn?val(r.n.h-r.n.l):0;tot+=mv;cv+=val(mvb(b,und,und));GR{double w=val(b.x[i].h-b.x[i].l);A[i]+=(hi[i]-lo[i])*w;E[i]+=val(r.g[i].h-r.g[i].l)*w;}}
 printf("region %d parents %zu used %d with ridge %.2f noise %.1f sampled min %.1f bound %.1f | slope width*w: true %.1f %.1f %.1f enclosure %.1f %.1f %.1f\n",REG,P.size(),cnt,(double)multi/cnt,noi/cnt,tot/cnt,cv/cnt,A[0]/cnt,A[1]/cnt,A[2]/cnt,E[0]/cnt,E[1]/cnt,E[2]/cnt);}
