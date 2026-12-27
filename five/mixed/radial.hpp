#pragma once
#include "test.hpp"
#include "gap.hpp"
// 沿单位圆的径向投影，只保留关于 c 和位移 v 的齐次条件。
// 使用 c/(c+Re v), Im v/(c+Re v)。限于 G<=11/2 且 d>=2。
struct Radial{
   static Cut cut(I a,I b,I h,I err=32){return {a-b,0,h,-b+err};}
   static I low(Arc u){
       if(u.width()>=N||mod(N/2-u.l,N)<=u.width())return -U;
       return min(co(u.l),co(u.r))-2;
   }
   static I high(Arc u){return -low(u+N/2);}
   template<class Fn>static void project(int d,Arc u,I a,I b,I h,Fn fn){
       // a c + b Re v + h Im v + v·R_u <= 0
       I l=low(u+(-N/4)),r=high(u+(-N/4));
       I m=(l+r)/2,x=low(u);
       I err=(r-m+1)*(d==2?2:1);
       if(d==4)err=(err+1)/2;
       fn(Test{cut(a,b+x,h+m,err+32),{},0});
   }
   template<class Fn>static void emit(Gap&g,Arc t,int j,int d,bool X,int u,Fn fn){
       I e=u%2?-1:1;
       Arc s=g.range[u/2];
       if(e<0)s=-s;
       if(!X){
           project(d,s-t+(-e*j*F),-co(j*F),0,0,fn);
           return;
       }
       I a=j*(F/2);
       for(int i:g.cols[u]){
           I f=low(g.range[i/2]+t+a);
           fn(Test{cut(f,-co(a),-sn(a)),{},0});
       }
       if(!u)return;
       Arc angle=s+e*a;
       if(e<0)angle=angle-t-t;
       project(d,angle,0,-co(a),-sn(a),fn);
       Arc delta0=angle+(-a);I k=divfloor(delta0.l,N);
       if(delta0.r<=(k+1)*N&&(delta0.width()||mod(delta0.l,N))){
           Arc r=delta0+(-k*N);
           Arc z{r.l/2,(r.r+1)/2};
           project(d,z+(a+N/4),0,0,0,fn);
       }
   }
};
