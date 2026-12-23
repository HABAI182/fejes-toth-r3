#include <array>
#define main main_gen
#include "s3_gen_certs.cpp"
#undef main
int main(int n,char**v){REG=atoi(v[1]);NDM=nodeMask(REG);Box b=domain(REG);std::mt19937_64 g(5);auto U=[&]{return (double)(g()>>11)*0x1p-53;};std::vector<std::pair<double,std::array<double,3>>> L;
 for(int it=0;it<3000000;it++){Box p;GR p.x[i]=pt(b.x[i].l+(i64)(U()*(double)(b.x[i].h-b.x[i].l)));if(skipQ(p))continue;i64 f=naive(p);if(f<=-LIM)continue;L.push_back({val(f),{val(p.x[0].l),val(p.x[1].l),val(p.x[2].l)}});}
 std::sort(L.begin(),L.end());printf("region %d valid %zu quantiles:",REG,L.size());for(double q:{0.,.001,.01,.1,.5})printf(" %.1f",L[(size_t)(q*L.size())].first);printf("\n");for(int i=0;i<6;i++)printf("   %.2f at %.4f %.4f %.4f\n",L[i*20].first,L[i*20].second[0],L[i*20].second[1],L[i*20].second[2]);}
