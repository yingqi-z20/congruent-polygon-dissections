// 记录严格在 P 外的半平面观测。角度 alpha 的单位为半周。
#include <vector>
#include <array>
#include <cmath>
#include <complex>
#include <cstdlib>
#include <stdexcept>
#include <algorithm>
#include <memory>
#include <deque>
#include <cstdint>
#include <cstdio>
#include <ctime>
using namespace std;
using I=int64_t;using W=__int128_t;using C=complex<double>;
constexpr I H=I(1)<<22,U=I(1)<<30;
constexpr double pi=3.14159265358979323846;
inline void ck(bool a){if(!a)throw logic_error("internal check");}
struct Box{
  array<I,5> m,r; // c,x,y,e,alpha
  double at(int j)const{return double(m[j])/H;}
};
struct Seed{int k;I frac,len=H;};
constexpr int DEG=9;
struct Tab{
   int n;I a;
   vector<I> table;
   static I cosine(I j,I n){
      j%=12*n;if(j<0)j+=12*n;
      if(j>6*n)j=12*n-j;
      if(j>3*n)return -cosine(6*n-j,n);
      constexpr I M=I(1)<<40;
      I x=I(W(3141592653589793LL)*j*M/(W(6000000000000000LL)*n));
      I y=I(W(x)*x/M),v=M,s=M;
      for(int k=1;k<=10;k++){
         v=I(W(v)*y/(W(M)*(2*k-1)*(2*k)));
         s+=(k%2?-v:v);
      }
      return s/(M/U);
   }
   Tab(int nn,I aa):n(nn),a(aa){
      ck(n>=5&&n<=40&&a>=0&&a<=H);
      for(int i=-DEG;i<=DEG;i++)for(int j=0;j<12*n;j++)
         table.push_back(cosine(j*H+I(i)*6*n*a,n*H));
   }
   I cs(int j,int i=0)const{
      ck(abs(i)<=DEG);j%=12*n;if(j<0)j+=12*n;
      return table[(i+DEG)*12*n+j];
   }
};
struct Term{int j,i,k,m;}; // exp(pi i j/6n) v^i 乘第 k 个变量，k=0 表常数。
struct Expr{
   Term w[36]{};int t=0;
   void add(int k,int j=0,int i=0,int m=1){
      ck(t<36);w[t++]={j,i,k,m};
   }
   void turn(int j,int i=0,int s=1){
      ck(abs(s)==1);
      for(int k=0;k<t;k++)w[k].j=s*w[k].j+j,w[k].i=s*w[k].i+i;
   }
   void reflect(){turn(0,0,-1);}
};
struct Lower{
    I mid;
    array<I,5> span;
    bool incompatible(Lower const& q)const{
        auto ok=[&](I a,I b){
            W z=W(a)*mid + W(b)*q.mid;
            if(z<=0)return false;
            for(int i=0;i<5;i++){
                W s=W(a)*span[i]+W(b)*q.span[i];
                z-=s<0?-s:s;if(z<=0)return false;
            }
            return true;
        };
        if(mid<=0&&q.mid<=0)return false;
        for(int i=0;i<5;i++)if((span[i]<0)!=(q.span[i]<0))
            if(ok(abs(q.span[i]),abs(span[i])))return true;
        return false;
    }
};
struct Few{
    int cnt=0;
    Lower data[4];
    bool impossible(Few const&q)const{
        for(int i=0;i<cnt;i++)for(int j=0;j<q.cnt;j++)
            if(!data[i].incompatible(q.data[j]))return false;
        return true;
    }
};
struct Plane{
   I z[5]{},g[5]{},bd=0;
   Plane(const Tab&t,Expr& x,int l,bool inside=false){
      int n=t.n;ck(l>=0&&l<n);z[0]=-t.cs(6)*H;
      I wt=1;
      for(int h=0;h<x.t;h++){
         auto [j,i,k,m]=x.w[h];ck(k>=0&&k<=4&&abs(i)<=DEG);
         j-=12*l+6;
         z[k]+=m*t.cs(j,i);
         g[k]+=m*i*t.cs(j+3*n,i);
         I u=k==0?abs(m):abs(m)*(3*H);
         bd+=u*i*i;wt+=k==0?1:abs(m);
      }
      ck(wt<=36);
      if(inside)for(int i=0;i<5;i++)z[i]=-z[i],g[i]=-g[i];
   }
   // 对 beta=0 的重心条件，正负两种相反的不等式。
   Plane(const Tab&t,int s){
      ck(abs(s)==1);
      z[0]=5*H*(t.cs(0,1)-U);
      z[1]=6*s*U;z[2]=4*s*t.cs(0,1);z[3]=4*s*t.cs(3*t.n,1);z[4]=2*s*U;
      g[0]=5*H*t.cs(3*t.n,1);g[2]=z[3];g[3]=-z[2];
      bd=29*H;
   }
   Lower boundLow(const Box& b,I a,I h)const{
      Lower l{};
      I m=z[0]-2048*H,der=g[0],rad=0;
      for(int i=0;i<4;i++){
         m+=z[1+i]*b.m[i];l.span[i]=z[1+i]*b.r[i];
         der+=g[i+1]*b.m[i];rad+=abs(g[i+1])*b.r[i];
      }
      I slope=I(W(der)*314159265359LL/(H*100000000000LL));
      l.mid=m+slope*(b.m[4]-a)-I(W(rad)*h/H)-I(W(bd)*U*h*h/(2*H*H));
      l.span[4]=slope*b.r[4];
      return l;
   }
   bool covers(const Box& b,I a)const{
      I m=z[0]-2048*H,der=g[0],rad=0;
      for(int i=0;i<4;i++){
         m+=z[1+i]*b.m[i]-abs(z[i+1])*b.r[i];
         der+=g[i+1]*b.m[i];rad+=abs(g[i+1])*b.r[i];
      }
      I shift=b.m[4]-a,wide=abs(shift)+b.r[4];
      I h=(315*wide+99)/100,d=(315*b.r[4]+99)/100;
      W proj=W(der)*shift*314159265359LL/100000000000LL;
      W low=W(m)*H+proj-W(abs(der))*d-W(rad)*h;
      return low>0&&2*low*H>W(bd)*U*h*h;
   }
};
struct Cert{
   vector<Plane> q;
   I a=0;
    bool residual(Box const& b,Few& f){
        I shift=abs(b.m[4]-a)+b.r[4];if(shift>H/16)return false;
        I d=(315*shift+99)/100;
        f.cnt=0;
        for(int j=0;j<int(q.size());j++){
            auto lo=q[j].boundLow(b,a,d);
            I r=0;for(I z:lo.span)r+=abs(z);
            if(lo.mid>r)continue;
            if(lo.mid<=-r||f.cnt==4){if(j)swap(q[j],q[0]);return false;}
            bool same=false;
            for(int k=0;k<f.cnt;k++)if(f.data[k].span==lo.span){
                f.data[k].mid=min(f.data[k].mid,lo.mid);same=true;break;
            }
            if(!same)f.data[f.cnt++]=lo;
        }
        return true;
    }
   bool covers(const Box& b){
      if(abs(b.m[4]-a)+b.r[4]>H/8)return false;
      for(int j=0;j<int(q.size());j++)if(!q[j].covers(b,a)){
         if(j)swap(q[0],q[j]);
         return false;
      }
      return true;
   }
};
