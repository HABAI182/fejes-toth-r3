// s1_regions.h : own normalised quotients. Sides in cells of pi/8 (nodes are integers), other coordinates dimensionless. h=pi/8.
// Explicit closed forms are used for every implicit quantity (no fixed-point iteration as in the author's regions.h).
#pragma once
#include "s1_core.h"
static d A0=0.1,W0=0.38,S0c=0.14,Q0=0.14,XF=0.40,R0=0.04,AC=0.1,AL=1.2,W1=0.38; // W1: flat threshold used when a<=A0 (charts 3,4,13,14 take angles up to pi-W1), W0 when a>A0
 // radii (radians; XF in cells)
static T Hh(const T&a){return kJ(Hj,a);} static J S128(){return pt(16)/pt(125);}
#define SKIP {if(X.chk){X.skip=true;return C(0);}}
#define SK(c) if(c)SKIP
// (1-cos w)/w
static T vers(const T&w){T h=.5*w;return h*sq(sincT(h));}
// --- type +, obtuse vertex: sides a<=b (cells), angle pi-w between them, c opposite.  F/(a w), a in rad.  it=b/a, mq=(4-b)/a, t=a/b
static T flatP(const T&a,const T&t,const T&b,const T&w,const T&it,const T&mq){T ar=Hh(a),br=Hh(b);T sa=sincT(ar),sb=sincT(br),ca=cosT(ar),cb=cosT(br),cw=cosT(w),sw=sincT(w),sinw=w*sw;
 T d1=ca*sb+t*sa*cb*cw,p1=t*sa*sinw,sc=sqrtT(sq(p1)+sq(d1)),d2=cb*t*sa+sb*ca*cw; if(!(lo(d1.s)>0&&lo(d2.s)>0)){X.bad=true;return C(0);}
 T q=sa*sb*vers(w)/((1+t)*sincT(br*(1+t))+sc);      // tan(e/2)=a w q , e=a+b-c
 T E=2*(q*TqT(sq(ar*w*q)));                          // e/(a w)
 T rcm=1-E*w,rc=1+t*rcm,c=b*rc;SK(lo(c.s)>4)         // (c-b)/a , c/b
 T mc=mq-rcm;SK(mc.s.h<0) SK(ar.s.h<=A0&&lo(w.s)>=W1) T ic=it+rcm;               // (4-c)/a , c/a
 T y1=p1/d1,A=y1*TqT(sq(y1)),Aq=TqT(sq(y1))*sa*sw/d1,y2=sb*sinw/d2,B=y2*TqT(sq(y2)),Bq=TqT(sq(y2))*sb*sw/d2;
 J ih=pt(1)/Hj;T r=Xav(c,b,kJ(ih,A),0,true,&rc,0)*Aq+Xav(c,a,kJ(ih,B),0,true,&ic,2,&mc)*Bq+Xav(b,a,kJ(ih,w),1,true,&it,4,&mq);
 T e=a*w*E;T m=tslT(a-e,a,8)+tslT(b-e,b,9)-tslT(c,c+e,10);r=r+E*(m-1);
 if(!(lo(mq.s)>=1)){T z=(1-mq)/w;J hi=full(E);d top=std::min(hi.h,z.s.h>0?z.s.h:0);if(!(top>=0))top=hi.h;  // -2 (a+b-pi/2)^+/(a w), 0<=.<=E on feasible points
   T ex=cst(Z0);ex.n=mk(0,top);r=r-2*ex;}
 return r;}
static T R1(const T*x){T a=x[0]*x[1];return flatP(a,x[0],x[1],x[2],1/x[0],(4-x[1])/a);}                // t,b,w
static T R11(const T*x){T b=4-x[1]*x[0],it=b/x[0];return flatP(x[0],x[0]/b,b,x[2],it,x[1]);}             // a,m,w
static T R12(const T*x){T a=x[0]*x[1],b=4-x[1];return flatP(a,a/b,b,x[2],b/a,1/x[0]);}                   // v,q,w
// --- type -, vertex between a and c=4-m a with angle pi-w.  F/(a w)
static T R2(const T*x){T a=x[0],m=x[1],w=x[2],c=4-m*a,ar=Hh(a),mr=ar*m;T sa=sincT(ar),sna=sinT(ar),ca=cosT(ar),sc=cosT(mr),cc=sinT(mr),cw=cosT(w),sw=sincT(w),sinw=w*sw;
 SK(c.s.h<lo(a.s)) SK(ar.s.h<=A0&&lo(w.s)>=W1) T d1=ca*sc+sna*cc*cw,p1=sna*sinw,sb=sqrtT(sq(p1)+sq(d1)),d2=cc*sna+sc*ca*cw;if(!(lo(d1.s)>0&&lo(d2.s)>0)){X.bad=true;return C(0);}
 T q=sa*sc*vers(w)/(cosT(ar*(1-m))+sb),E=2*(q*TqT(sq(ar*w*q))),mb=1-m-E*w;SK(mb.s.h<0) T b=4-a*mb;SK(b.s.h<lo(a.s))
 T y1=p1/d1,A=y1*TqT(sq(y1)),Aq=TqT(sq(y1))*sa*sw/d1,y2=sc*sinw/d2,Cv=y2*TqT(sq(y2)),Cq=TqT(sq(y2))*sc*sw/d2;J ih=pt(1)/Hj;T rc=c/a,rb=b/a;
 T r=Xav(b,c,kJ(ih,A),1,false,0,0)*Aq+Xav(c,a,kJ(ih,w),1,true,&rc,2,&m)+Xav(b,a,kJ(ih,Cv),1,true,&rb,4,&mb)*Cq;T e=a*w*E;
 return r+E*(tslT(a-e,a,8)+tslT(b-e,b,9)+tslT(c-e,c,10)-3);}
// --- type +, small a, angle B (rad) between a and c<=b.  F/a.  t=a/c, it=c/a, rq=(4-c)/a
static T smallP(const T&a,const T&t,const T&c,const T&B,const T&it,const T&rq,T&s1){T ar=Hh(a),cr=Hh(c);T sa=sincT(ar),sc=sincT(cr),ca=cosT(ar),cc=cosT(cr),cB=cosT(B),sB=sinT(B);
 T Px=sc*sB,Cx=cc*t*sa-sc*ca*cB,sb=sqrtT(sq(Px)+sq(Cx));T nu=cc*(.5*t)*sq(sincT(.5*ar))-sa*sc*cB,y=nu/(sb+sc);s1=2*(y*TqT(sq(ar*y)));SK(s1.s.h<0)
 T b=c+a*s1;SK(lo(b.s)>4) T rb=1+s1*t,d=ca*sc-t*sa*cc*cB;if(!(lo(d.s)>0)){X.bad=true;return C(0);}
 T rr=rq-s1;SK(rr.s.h<0) T y1=t*sa*sB/d,A=y1*TqT(sq(y1)),Ac=TqT(sq(y1))*sa*sB/d,Cn=ang2T(Px,Cx);J ih=pt(1)/Hj;
 return kJ(pt(1)+S128(),s1)-1+Xav(b,c,kJ(ih,A),0,true,&rb,0)*Ac-Dq(a,c,kJ(ih,B),it,rq,2)-Dq(a,b,kJ(ih,Cn),it+s1,rr,4);}
static bool clu(const T&s1,const T&q,const T&a){const d e=1+0x1p-11;return s1.s.h<=S0c*e&&Hh(q).s.h<=Q0*e&&Hh(a).s.h<=AC*e;} // cluster charts 5,6 are run on radii enlarged by 1+2^-10
static bool apex(const T&s1,const T&q,const T&a){return R0>0&&AC<A0&&lo(Hh(a).s)>=AC&&Hh(q).s.h<=R0;} // type +: b>=c so max distance to 90 is q
static T R3(const T*x){T s1,a=x[0]*x[1];SK(lo(Hh(a).s)>A0) T r=smallP(a,x[0],x[1],x[2],1/x[0],(4-x[1])/a,s1);if(X.chk&&(clu(s1,4-x[1],a)||apex(s1,4-x[1],a)))X.skip=true;return r;}    // t,c,B
static T R13(const T*x){T s1,q=x[1]*x[0],c=4-q;T r=smallP(x[0],x[0]/c,c,x[2],c/x[0],x[1],s1);if(X.chk&&(clu(s1,q,x[0])||apex(s1,q,x[0])))X.skip=true;return r;}         // a,m,B
static T R14(const T*x){T s1,a=x[0]*x[1],c=4-x[1];SK(lo(Hh(a).s)>A0) T r=smallP(a,a/c,c,x[2],c/a,1/x[0],s1);if(X.chk&&(clu(s1,x[1],a)||apex(s1,x[1],a)))X.skip=true;return r;}           // v,q,B
// --- type -, small a, c=4-m a.  F/a
static T R4(const T*x){T a=x[0],m=x[1],B=x[2],ar=Hh(a),mr=ar*m,c=4-m*a;T sa=sincT(ar),sna=ar*sa,ca=cosT(ar),sc=cosT(mr),cc=sinT(mr),cB=cosT(B),sB=sinT(B);
 T Px=sc*sB,Cx=cc*sna-sc*ca*cB,sb=sqrtT(sq(Px)+sq(Cx)),y=(cc*(.5*ar)*sq(sincT(.5*ar))-sa*sc*cB)/(sb+sc),dl=2*(y*TqT(sq(ar*y)));T rr=dl-m;SK(rr.s.h<0) T b=4-a*rr;
 T d=ca*sc-sna*cc*cB;if(!(lo(d.s)>0)){X.bad=true;return C(0);}T y1=sna*sB/d,A=y1*TqT(sq(y1)),Aa=TqT(sq(y1))*sa*sB/d,Cn=8-kJ(pt(1)/Hj,ang2T(Px,Cx));J ih=pt(1)/Hj;
 if(X.chk&&((dl.s.h<=S0c*(1+0x1p-11)&&ar.s.h<=AC*(1+0x1p-11))||(AC<A0&&lo(ar.s)>=AC&&mr.s.h<=R0&&(ar*rr).s.h<=R0))){X.skip=true;return C(0);}
 return kJ(pt(1)+S128(),dl)-1+Xav(b,c,kJ(ih,A),1,false,0,0)*Aa-Dq(a,c,kJ(ih,B),c/a,m,2)-Dq(a,b,Cn,b/a,rr,4);}
// --- apex x with both sides near pi/2: b=4-r, c=4-r z (r cells), angle A (cells).  F/(r h)
static T avgD(const T&b,const T&c,const T&s,const T&rho,int id){ // [K(b,c,90+s rho)-K(b,c,90)]/rho ; s rho = signed deviation (rad)
 T out;bool f=true;J ih=pt(1)/Hj;T dv=kJ(ih,rho*s);Ce cb=cells(b.s,4),cc=cells(c.s,4);bool pos=s.s.h>=0,neg=-s.s.n<0;
 for(int i=cb.a;i<=cb.b;i++)for(int j=cc.a;j<=cc.b;j++){T u=loc(b,i,4),v=loc(c,j,4);Mir p=mir(u,i),q=mir(v,j);const int*Cc=CT[p.I*2+q.I],*Rc=RT[p.I*2+q.I];bool x=p.m!=q.m;T s1=1-q.U;T b1=mn(p.U*s1,q.U*(1-p.U),id),b2=mn(p.U*q.U,s1*(1-p.U),id+1);
  for(int dir=-1;dir<=1;dir+=2){if(dir>0?!pos:!neg)continue;T S=dir>0?capT(s,0,1e300):capT(s,-1e300,0),D=dir>0?capT(dv,0,1e300):-capT(dv,-1e300,0);Ce cd=cells(D.s,4);T cum=C(0);
   for(int n=0;n<=cd.b;n++){int k=dir>0?4+n:3-n,kk=x?7-k:k;T V=bilc(u,v,DV(i,j),DV(i,j+1),DV(i+1,j),DV(i+1,j+1));T g=8*V+(2.*(Cc[kk+1]-Cc[kk]))*b1+(2.*(Rc[kk+1]-Rc[kk]))*b2;
    if(n>=cd.a){T r;if(n==0)r=g;else r=g+(cum-(d)n*g)/capT(D,n,n==3?1e300:n+1);r=S*r;out=f?r:hu(out,r);f=false;}cum=cum+g;}}}
 return kJ(I6,out);}
static T node90(const T&r,const T&rh,const T&a,int id){ // [K(4-r rh,a,90)-K(4,a,90)]/(r h) , only Delta-node 4 enters
 T U=r*rh,out;bool f=true;Ce ca=cells(a.s,4);for(int j=ca.a;j<=ca.b;j++){T v=loc(a,j,4);Mir q=mir(v,j);T V=C(VT[15+j][4]-VT[20+j][4])+(d)(VT[16+j][4]-VT[21+j][4]-VT[15+j][4]+VT[20+j][4])*v;
  T b1=mn(rh*(1-q.U),q.U*(1-U)/r,id),b2=mn(rh*q.U,(1-q.U)*(1-U)/r,id+1);T e=.25*((d)CT[q.I][4]*b1+(d)RT[q.I][4]*b2);T g=rh*V+(q.m?e:-e);out=f?g:hu(out,g);f=false;}
 return kJ(pt(8)*I6,out);}
static T R7(const T*x){T r=x[0],z=x[1],A=x[2],R=Hh(r),Q=z*R,Ar=Hh(A);bool low=A.s.h<=4,high=lo(A.s)>=4;if(!low&&!high){X.bad=true;return C(0);}
 T cr=cosT(R),cq=cosT(Q),cA=cosT(Ar),sA=sinT(Ar),scr=sincT(R),scq=sincT(Q);T n0=z*scq*cr-scr*cq*cA,n1=scr*cq-z*scq*cr*cA; // cos-sine numerators at the two far vertices
 T sav=sqrtT(sq(cq*sA)+sq(R*n0));T N=cA*(.5*sq(sincT(.5*R))+cr*(.5*sq(z))*sq(sincT(.5*Q)))-z*scr*scq;T y=R*N/(sav+sA);T dq=2*(y*TqT(sq(R*y)));      // (a_v-A)/rho
 T dc=kJ(pt(1)/Hj,R*dq);T a=low?A+dc:8-A-dc,tA=low?A:8-A;SK(lo(a.s)>=4-XF) SK(Hh(a).s.h<=AC) SK(lo(a.s)>4)
 T dth=low?-dq:dq;T F=1+z+dth;{T m=tslT(tA,a,9);F=F+2*(dth*m);}
 {T U=r,W=z*r;Ce cE=cells(A.s,8);T out;bool f=true;for(int k=cE.a;k<=cE.b;k++){T w=loc(A,k,8);T d1=lin(VT[19],k,w)-lin(VT[24],k,w),d2=lin(VT[18],k,w)-2*lin(VT[19],k,w)+lin(VT[24],k,w);
   T e=(1+z)*d1+(z*r)*d2+.25*((z*(1-U))*lin(CT[0],k,w)+(z*r)*lin(RT[0],k,w));out=f?e:hu(out,e);f=false;}F=F-kJ(pt(8)*I6,out);} // br(U,W)=W(1-U) since W<=U ; br(U,1-W)=UW since U+W<=1
 for(int side=0;side<2;side++){T q=side==0?n0/(cq*sA):n1/(cr*sA);T bq=q*TqT(sq(R*q));T s=high?bq:-bq;T sd=side==0?4-r:4-z*r;F=F-avgD(sd,a,s,R,10+2*side)-node90(r,side==0?C(1):z,a,14+2*side);}
 return F;}
// --- frame: X>=Y=X s>=Z.   mode 0: type +, all angles<=90 (Z=Y t);  1: type +, last angle>=90, coordinate tau=Z/(X Y); 2: type - (Z=Y t).   (6000/pi) F/(X Y)
static T frame(const T*x,int mode){T Xx=x[0],s=x[1],t=mode==1?x[2]*Xx:x[2];d G=mode==2?-1:1;T Y=Xx*s,Zt=Y*t,P=Hh(Xx),Q=Hh(Y),R=Hh(Zt),st=s*t;
 T sP=sincT(P),sQ=sincT(Q),sR=sincT(R),cP=cosT(P),cQ=cosT(Q),cR=cosT(R),snP=P*sP,snQ=Q*sQ,snR=R*sR;J h=Hj,h2=Hj*Hj,ih=pt(1)/Hj;
 auto hv=[](const T&x){return .5*sq(sincT(.5*x));};
 T df=t*sR-kJ(h,Xx*sP*sQ);if(mode==0)SK(df.s.h<0) if(mode==1){T dg=x[2]*sR-kJ(h,sP*sQ);SK(lo(dg.s)>0)}      // sign of sinR - sinP sinQ
 T cqr=cQ*cR,cpr=cP*cR,cpq=cP*cQ;
 T ux=kJ(h,sP-G*(snQ*sR*st))/cqr,uy=kJ(h,sQ-G*(snP*sR*t))/cpr,uzY=kJ(h,t*sR-G*(snP*sQ))/cpq,uzX=kJ(h,st*sR-G*(sP*snQ))/cpq;
 T dx=Xx*ux,dy=Y*uy,dz=Y*uzY;if(!(mag(dx.s)<.38&&mag(dy.s)<.38&&mag(dz.s)<.38&&Xx.s.h<=.5)){X.bad=true;return C(0);}
 T Dx=kJ(ih,ux*NqT(sq(dx))),Dy=kJ(ih,uy*NqT(sq(dy))),nzq=NqT(sq(dz)),DY=kJ(ih,uzY*nzq),DX=kJ(ih,uzX*nzq);
 auto two=[&](const T&num,const T&den,const T&sc){T q=num/den;return kJ(ih,2*(q*TqT(sq(sc*q))));}; T XY=Xx*Y;
 T ex=two((G*kJ(h2,sQ*sR*st)-kJ(h2*h,sP*Y*(hv(Q)+cQ*sq(t)*hv(R))))/cqr,cP+sqrtT(1-sq(dx)),XY);
 T ey=two((G*kJ(h2,sP*sR*t)-kJ(h2*h,sQ*Xx*(hv(P)+cP*sq(st)*hv(R))))/cpr,cQ+sqrtT(1-sq(dy)),XY);T ez;d kz=mode==0?1:-1;
 if(mode==1){DY=-DY;DX=-DX;ez=x[2]-DY/Xx; // Z/(XY)-|D_z|/(XY), |D_z|/(XY)= (h^2 sP sQ - h sR tau)/(cP cQ) N/h
   ez=x[2]-kJ(ih,(kJ(h2,sP*sQ)-kJ(h,sR*x[2]))/cpq*nzq);}
 else ez=two((G*kJ(h2,sP*sQ)-kJ(h2*h,t*sR*Xx*(hv(P)+cP*sq(s)*hv(Q))))/cpq,cR+sqrtT(1-sq(dz)),XY);
 (void)kz;bool lt=G>0,lz=mode==0;
 T r=558*(ex+ey+ez)+140*(Dx*(1+t)+Dy*(1+st)+DY+DX);d kl=lt?175.5:24,kz2=lz?175.5:24;
 r=r-st*(46+kl*(Dx*Xx))-t*(46+kl*(Dy*Y))-(46+kz2*(DY*Y))-(lt?333.:-213.)*(t*Dx+st*Dy)-(lz?333.:-213.)*DX;return r;}
static T R8(const T*x){return frame(x,0);} static T R9(const T*x){return frame(x,1);} static T R10(const T*x){return frame(x,2);}
// --- clusters: linear lower bounds; every loss is monotone, evaluated with own constants on the box (see step1 report)
static J clP(J a,J q,J s,J&g2){a=mk(0,a.h);q=mk(0,q.h);s=mk(0,s.h);J A=pt(a.h),Qh=pt(q.h),s_=pt(s.h);J S=A/Hj,W=Qh/Hj;J ha=A*pt(.5);J ta=sinJ(ha)/cosJ(ha),cq=cosJ(Qh),tq=sinJ(Qh)/cq,k=pt(1)/Sq(sqJ(ha)),th=ta/ha,sig=pt(1)/Sq(sqJ(A));
 J xs=s_*sig/cq+ta*tq;J nx=Nq(sqJ(xs)),cn=sqrtJ(pt(1)-sqJ(xs));J ns=nx*sig/cq/Hj,nu=nx*ta/cq; // |nu| <= ns s1 + nu * (r/h or q/h)
 J kap=s_*k,lam=sqrtJ(pt(1)-sqJ(kap));J z=sinJ(ha)/cq;J rh=Nq(sqJ(z))*(pt(1)/k)/cq,rl=pt(1)-th*sqJ(kap)/(pt(1)+lam);J c3=pt(213)*ta/(cn*cq);
 J hyp=S+W;if(!(hyp.h<1&&(ns*s_+nu*W).h<1&&(rh*S).h<1&&(pt(2)*W).h<1)){g2=mk(-INF,INF);return g2;}
 J up1=pt(558)*th*s_*sqJ(k)/(pt(1)+lam)+pt(140)*S*rh+pt(280)*ns+pt(140)*nu*S+pt(2)*c3*S;J up2=pt(133)*W*rh+pt(280)*nu+pt(3)*c3;
 g2=mk(lo(pt(33.5)*rl+pt(92)-up2),INF);return mk(lo(pt(846)-up1),INF);} // the 46 S s1 term (>=0) is dropped
static J clM(J a,J s){J A=pt(a.h),s_=pt(s.h),S=A/Hj,ha=A*pt(.5),qm=A*s_,cq=cosJ(qm),k=pt(1)/Sq(sqJ(ha)),th=sinJ(ha)/cosJ(ha)/ha,kap=s_*k,lam=sqrtJ(pt(1)-sqJ(kap)),x=s_/Sq(sqJ(A))/cq,n=Nq(sqJ(x))/Sq(sqJ(A))/cq/Hj,z=sinJ(ha)/cq,rh=Nq(sqJ(z))/k/cq;
 if(!((n*s_).h<1&&(rh*S).h<1&&(S+S*s_).h<1))return mk(-INF,INF);J up=pt(558)*th*s_*sqJ(k)/(pt(1)+lam)+pt(140)*S*rh+pt(76)*S*S*s_*rh+pt(280)*n;return mk(lo(pt(846)-up),INF);}
