// 搜索器。浮点测试只选择有限证书，数值不参加证明。
#include <algorithm>
#include <cstdint>
#include <cmath>
#include <vector>
#include <complex>
#include <utility>
#include <map>
#include <array>
#include <cstdio>
#include <stdexcept>
using namespace std;
using C=complex<double>;
using I=int64_t;
using W=__int128_t;
using K=uint64_t;
constexpr double pi=3.14159265358979323846;
constexpr int MAXD=12;
constexpr I U=I(1)<<30,H=I(1)<<23;
inline void must(bool x){if(!x)throw logic_error("invalid certificate");}
struct Obs{ K id; int k,need,plane; };
struct Point{I x,y;};
struct Finder{
 int n;
 double ap,c,eps;
 C w[3],r[2],t[2],normals[64];
 vector<Obs> obs;
 int flags=3;
 Finder(int sides):n(sides){
   must(n>=5&&n<=50);
   ap=cos(pi/n);
   for(int i=0;i<n;i++)normals[i]=polar(1.,-pi*(2*i+1)/n);
   for(int k=0;k<3;k++)w[k]=polar(1.,2*pi*k/3);
 }
 void start(double h,double x,double y,double a,double d){
    c=h;t[0]={x,y};t[1]={x,-y};r[0]=polar(1.,pi*a/3);r[1]=conj(r[0]);eps=d;
 }
 struct Q{C z;int d;K id;};
 template<bool T> bool seeing(Q q,int k,int need){
   C x=c+w[k]*q.z;
#ifdef PRIME_TIGHT
   double e=(!q.id&&k==0)?0.00000005:eps;
#else
   double e=(!q.id&&k==0)?0.000002:eps;
#endif
   int plane=-1;
   double m=norm(x);
   if(m<(ap-e)*(ap-e)){
      if(!need)return false;
   }else if(!T&&m>(1+e)*(1+e)){
      return !need;
   }else{
      double d=-5;
      for(int l=0;l<n;l++){
         double z=real(x*normals[l]);
         if(z>d)d=z,plane=l;
      }
      if(need?d>=ap-e:d<=ap+e)return false;
   }
   if(T)obs.push_back({q.id,k,need,plane});
   return true;
 }
 // 证明一条父子边取值 v 不可能。
 template<bool T> bool noEdge(Q q,int e,int v){
   if(!q.d)return false;
   size_t pos=T?obs.size():0;
   int k=e%3,j=(e%6)/3;
   C a=t[j]*conj(w[k]);
   Q z={e<6?r[j]*q.z+a:r[j^1]*(q.z-a),q.d-1,K(0)};
   if(T)z.id=q.id*16+(e+1);
   if(e<6){ // 子结点上为入边，位于第 k 行
      int mate=6+k+3*(j^1);
      if(v){
        if(seeing<T>(z,k,0)||noA<T>(z,k,0)||((flags&1)&&noEdge<T>(z,mate,0)))return true;
      }else if(seeing<T>(z,k,1)&&noEdge<T>(z,mate,1)&&noA<T>(z,k,1))return true;
   }else{ // 子结点上为出边，位于第 3+j 行
      int h=3*j;
      if(v){
        if(noA<T>(z,3+j,1))return true;
        if(flags&1)for(int l=0;l<3;l++)if(l!=k&&noEdge<T>(z,h+l,0))return true;
      }else if(noEdge<T>(z,h+(k+1)%3,1)&&noEdge<T>(z,h+(k+2)%3,1)&&noA<T>(z,3+j,0))return true;
   }
   if(T)obs.resize(pos);
   return false;
 }
 template<bool T> bool noA(Q q,int skip,int v){
   size_t pos=T?obs.size():0;
   if(v){
     for(int k=0;k<3;k++)if(k!=skip&&seeing<T>(q,k,0))return true;
     if(!q.d)return false;
     for(int j:{0,1})if(3+j!=skip){
        int h=j*3;
        if(noEdge<T>(q,h,1)&&noEdge<T>(q,h+1,1)&&noEdge<T>(q,h+2,1))return true;
        if(T)obs.resize(pos);
     }
     if(q.d>1&&(flags&2))for(int k=0;k<3;k++)if(k!=skip)
        if(noEdge<T>(q,6+k,0)||noEdge<T>(q,9+k,0))return true;
   }else{
     if(!q.d)return false;
     for(int k=0;k<3;k++)if(k!=skip){
        if(seeing<T>(q,k,1)&&noEdge<T>(q,6+k,1)&&noEdge<T>(q,9+k,1))return true;
        if(T)obs.resize(pos);
     }
     if(q.d>1&&(flags&2))for(int j:{0,1})if(3+j!=skip)
        for(int k=0;k<3;k++)if(noEdge<T>(q,3*j+k,0))return true;
   }
   return false;
 }
 template<bool T> bool find(Point p,int d){
   if(T)obs.clear();
   Q q={C(double(p.x)/H-c,double(p.y)/H),d,0};
   return noA<T>(q,-1,1)&&noA<T>(q,-1,0);
 }
 bool search(Point p,int d){return find<false>(p,d)&&find<true>(p,d);}
};
