#pragma once
#include "angles.hpp"
// 掩码是在以半步为单位的圆周上，圆心向两侧各扩张 2 个半步的开弧。
// 由不共振，所有端点也可当作禁用。
struct Pattern{
   vector<int> missing,occupied;
   Pattern(int code,int i,int d){
      for(int j=1;j<=5;j++)if(!(code&(1<<j))&&!(code&(1<<(11-j))))missing.push_back(j);
      for(int j=i;j<=i+d;j++)if(code&(1<<j))occupied.push_back(2*(j-i)-d);
   }
   static bool blocked(Arc z,unsigned mask){
      if(!mask)return false;
      I l=mod(z.l,N),r=l+min(z.width(),N);
      for(int i=int(l/(F/2));i<=int(r/(F/2));i++){
         bool covered=false;
         for(int k=i-1;k<=i+2;k++)if(mask&(1u<<((k+22)%22)))covered=true;
         if(!covered)return false;
      }
      return true;
   }
   static bool pair_ok(Arc s,Arc t,Arc diff,unsigned ma,unsigned mb){
      // s=t0+a, t=t0-b, s-t=a+b
      if(!ma||!mb)return true;
      const I step=F/2;
      for(int i=int(divfloor(s.l,step));I(i)*step<s.r;i++){
         if(blocked({i*step,(i+1)*step-1},ma))continue;
         I l=max(t.l,max(i*step,s.l)-diff.r),r=min(t.r,min((i+1)*step,s.r)-max(diff.l,F));
         if(l>=r)continue;
         for(int j=int(divfloor(l,step));I(j)*step<r;j++)if(!blocked({j*step,(j+1)*step-1},mb))return true;
      }
      return false;
   }
   bool permits(Arc a,Arc b,Arc t,Arc sum)const{
      unsigned ma=0,mb=0,m0=0;
      for(int g:occupied){
         m0|=1u<<((22-g)%22);
         if(a.r<=F)mb|=1u<<((22-g)%22);
         for(int k:missing)if(a.r<=2*k*F&&b.r<=2*k*F){
            ma|=1u<<((22-g-2*k)%22);
            mb|=1u<<((22-g+2*k)%22);
         }
      }
      if(blocked(t+a,ma)||blocked(t-b,mb)||!pair_ok(t+a,t-b,sum,ma,mb))return false;
      // p0 的三个直接列中，至少有一列的法向不与任何 X 顶点冲突。
      if(blocked(t,m0)&&blocked(t+a,m0)&&blocked(t-b,m0))return false;
      return true;
   }
};
inline vector<Pattern> patterns(int m,int d){
   vector<Pattern> z;
   for(int i=1;i+d<=10;i++)for(int k=0;k<(1<<(d-1));k++){
      int b=((1<<d)|1|(k<<1))<<i;
      if(!(b&((1<<5)|(1<<6))))continue;
      Pattern p(b,i,d);
      if((p.missing.empty()?0:p.missing.back())==m)z.push_back(p);
   }
   ck(!z.empty());return z;
}
