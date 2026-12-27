#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <complex>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iomanip>
#include <iostream>
#include <fstream>
#include <unordered_map>
#include <unordered_set>
#include <random>
#include <vector>
#include "cadical.hpp"
using namespace std;
using Z=complex<double>;
using V=vector<int>;using D=vector<double>;using P=vector<Z>;
constexpr double eps=1e-8,pi=3.141592653589793;
double dot(Z p,Z q){return real(p*conj(q));}
void clean(D&v){sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end(),[](auto x,auto y){return y-x<eps;}),v.end());}
Z mid(const P&p){Z x=0.;for(Z y:p)x+=y;return x/double(p.size());}
pair<double,double> range(const P&p,Z u){
 double lo=1e10,hi=-1e10;
 for(Z x:p)lo=min(lo,dot(x,u)),hi=max(hi,dot(x,u));
 return {lo,hi};
}
void cut(const P&p,Z n,double h,P&l,P&r){
 Z a=p.back();double x=dot(a,n)-h;
 for(Z b:p){
  double y=dot(b,n)-h;
  if(x*y<0&&min(abs(x),abs(y))>eps){
    Z c=a+(b-a)*x/(x-y);l.push_back(c);r.push_back(c);
  }
  if(y<eps)l.push_back(b);if(y>-eps)r.push_back(b);a=b;x=y;
 }
 assert(l.size()>=3&&r.size()>=3);
}
void split(vector<P>&cells,Z n,const D&H){
 vector<P>out;
 for(auto&p:cells){
   auto [lo,hi]=range(p,n);
   for(auto it=upper_bound(H.begin(),H.end(),lo+eps);it!=H.end()&&*it<hi-eps;++it){
     P a,b;cut(p,n,*it,a,b);out.push_back(move(a));p=move(b);
   }
   out.push_back(move(p));
 }
 cells.swap(out);
}
uint64_t hashp(Z x){return llround(x.real()*1e7)*10000000007ull+llround(x.imag()*1e7);}

using Key=array<uint16_t,12>;
struct Kh{
 size_t operator()(Key const&k)const{size_t h=0;for(int v:k)h=h*65537+v;return h;}
};
struct C6{
 Z U[24],T,z;
 double d;int t,dep,flags;
 D H[4],g;
 vector<P>base,sample;
 unordered_map<Key,int,Kh>table;
 bool full(Z x)const{for(int j=0;j<12;j++)if(abs(dot(U[j],x))>d+eps)return false;return true;}
 bool pin(Z x,int j)const{for(int k=0;k<4;k++)if(abs(dot(x,U[(j*4+3*k)%24]))>d+eps)return false;return true;}
 Key key(Z x)const{
   int l=int(floor(arg(x)*3/pi+.5));x*=U[(-4*l+24)%24];if(imag(x)<0)x=conj(x);
   Key k;
   for(int j=0;j<12;j++){
     double a=dot(x,U[j]);auto &h=H[j%4];k[j]=lower_bound(h.begin(),h.end(),a)-h.begin();
   }
   return k;
 }
 int find(Z x)const{
   if(!full(x))return 0;
   auto it=table.find(key(x));if(it==table.end()){cerr<<"unknown x "<<x<<endl;abort();}
   return it->second;
 }
 vector<pair<Z,int>>L;
 int num=0,nv=1;
 CaDiCaL::Solver sat;
 void init(double d0,int t0,int dep0,int f){
   d=d0;t=t0;dep=dep0;flags=f;
   for(int j=0;j<24;j++)U[j]=polar(1.,pi*j/12);
   z=U[2];T=U[t];
   g={-d,d};if(!(f&1))g.push_back(0);
   for(int i=0;i<dep;i++){
      D b=g;
      for(double x:g)for(int j=0;j<24;j++){
        double y=x+real(U[j]);if(abs(y)<d+eps)b.push_back(y);
      }
      clean(b);g=b;
   }
   g.push_back(0);
   if(f&2)for(int j=0;j<24;j++)g.push_back(real(U[j]));
   if(f&4)for(int j=0;j<24;j++)for(int k:{-1,1})if(abs(k*d+real(U[j]))<d+eps)g.push_back(k*d+real(U[j]));
   clean(g);cerr<<" H "<<g.size()<<flush;
   for(int s=0;s<4;s++)H[s]=g;
   Z a=d*Z(1.,tan(pi/24));base={{0.,d,a,U[1]*a,U[2]*d}};
   for(int j=0;j<12;j++)split(base,U[j],H[j%4]);
   for(auto&p:base){auto h=table.emplace(key(mid(p)),++nv);if(!h.second){cerr<<"dup "<<mid(p)<<endl;abort();}}
   sat.set("quiet",1);sat.configure("sat");sat.clause(-1);sat.reserve(nv);
   num=nv;cerr<<" X "<<nv<<flush;
   int r=ceil(2*d)+3;
   for(int j=-r;j<=r;j++)for(int k=-r;k<=r;k++){
      Z x=j*z.real()+Z(0.,j*.5+k);
      if(abs(x)<d/cos(pi/8)+.58)L.emplace_back(x,1000+100*j+k);
   }
   P F={0.,1./sqrt(3.),U[2]*.5};
   sample={F};
   for(int j=0;j<12;j++){
      D h;auto [lo,hi]=range(F,U[j]);
      for(auto [x,k]:L){
        double v=dot(x,U[j]);
        for(int r:{0,t,-t})for(double u:H[(j+r+24)%4])if(u-v>lo+eps&&u-v<hi-eps)h.push_back(u-v);
      }
      clean(h);cerr<<" "<<h.size()<<flush;
      split(sample,U[j],h);
      if(sample.size()>2000000){cerr<<" CAP "<<sample.size()<<endl;exit(1);}
   }
   cerr<<" samples="<<sample.size()<<endl;
 }
 void exactly(V const&a){
   for(int k:a)sat.add(k);sat.add(0);
   for(int j=0;j<a.size();j++)for(int k=0;k<j;k++)sat.clause(-a[k],-a[j]);
 }
 int yes=0,no=0;
 void make(int cnt,int phase){
   mt19937 rng{666};if(phase)shuffle(sample.begin(),sample.end(),rng);
   int off[6]={100,1,-99,-100,-1,99};
   for(auto&p:sample){
     if(cnt--<=0)break;
     Z r=mid(p);
     struct Color{int x,u,v;};
     unordered_map<int,int>src,tar;
     vector<V>ll;
     V count;int total=0;
     for(auto [w,i]:L){
       Z x=w+r;
       if(full(x)){
         int a=find(x*conj(T)),b=find(x*T);count.push_back(a);count.push_back(b);
         assert(a&&b);
         src.emplace(i*2,ll.size());ll.push_back({-a});
         src.emplace(i*2+1,ll.size());ll.push_back({-b});
       }
       int h=find(x);
       for(int j=0;j<3;j++)if(pin(x,j)){
         total++;if(h)count.push_back(h);
         tar.emplace(i*3+j,ll.size());ll.push_back({h?h:1});
       }
     }
     if(total==0||ll.empty()){cerr<<"empty "<<r<<endl;abort();}
     for(auto [u,l]:src){
       int i=u/2,m=u%2;
       for(int j=0;j<6;j++){
         int b=i+off[(j-m+6)%6];
         auto q=tar.find(b*3+j%3);if(q==tar.end())continue;
         int id=++nv;ll[l].push_back(id);ll[q->second].push_back(id);
       }
     }
     for(auto&v:ll)exactly(v);
   }
 }
 void solve(int cap,string save){
    sat.limit("conflicts",cap);
    auto b=sat.solve();
    cout<<d<<" "<<t<<" "<<dep<<" "<<flags<<" "<<num<<" "<<sample.size()<<" "<<nv<<" "<<b<<" "<<clock()/double(CLOCKS_PER_SEC)<<endl;
    if(b==10){
      ofstream f(save);f<<d<<" "<<t<<" "<<dep<<" "<<flags<<" "<<num<<" "<<sample.size()<<" "<<nv<<endl;
      for(int j=2;j<=num;j++)f<<(sat.val(j)>0);f<<endl;
    }
 }
};
int main(int argc,char**argv){
 C6 c;c.init(atof(argv[1]),atoi(argv[2]),atoi(argv[3]),atoi(argv[4]));
 int budget=atoi(argv[5]);if(!budget)return 0;
 c.make(atoi(argv[6]),atoi(argv[7]));
 c.solve(budget,argv[8]);
}
