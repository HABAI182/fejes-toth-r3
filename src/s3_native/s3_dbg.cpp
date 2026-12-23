#define main main_gen
#include "s3_gen_certs.cpp"
#undef main
int main(int n,char**v){REG=atoi(v[1]);NDM=nodeMask(REG);Box b;GR{b.x[i].l=(i64)(atof(v[2+2*i])*ONE);b.x[i].h=(i64)(atof(v[3+2*i])*ONE);}
 T x[3];ctx(false,false,true,0,0);put(b,x);T r=ev(x);printf("naive bad %d ovf %d [%g %g]\n",X.bad,OVF,val(r.s.l),val(r.s.h));
 unsigned u;for(int k=0;k<3;k++){ctx(true,false,false,k?u:0,k==2?u:0);put(b,x);r=ev(x);if(!k)u=X.und;printf("mode%d und %x bad %d ovf %d s[%g %g] n[%g %g]",k,X.und,X.bad,OVF,val(r.s.l),val(r.s.h),r.hn?val(r.n.l):0,r.hn?val(r.n.h):0);GR printf(" g[%g %g]",val(r.g[i].l),val(r.g[i].h));printf(" mv %g\n",val(mvb(b,k?u:0,k==2?u:0)));}
 Res t=test(b);printf("test code %d v %g dim sl %g %g %g\n",t.code,val(t.v),t.sl[0],t.sl[1],t.sl[2]);}
