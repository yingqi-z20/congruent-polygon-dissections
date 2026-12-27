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

using ORB=pair<int,int>;
const double h2=sqrt(2.);
struct D4{
 Z u[8],v[4];D T[2],H[2];double d,a;

 int dep,flags,dep2,n=1,m=1,cl=0;
 CaDiCaL::Solver sat;vector<P>base,sample;
 unordered_map<uint64_t,int>table;
 uint64_t key(Z x)const{
   int k[8];
   for(int i=0;i<4;i++){D const&g=H[i%2];double t=dot(x,u[i]);k[i]=lower_bound(g.begin(),g.end(),t)-g.begin();k[i+4]=g.size()-k[i];}
   uint64_t l=~0ull;
   for(int j=0;j<8;j+=2)for(int s:{-1,1}){uint64_t t=0;for(int i=0;i<4;i++)t=(t<<16)+k[(j+s*i)&7];l=min(l,t);}
   return l;
 }
 bool in(Z x)const{return max(abs(x.real()),abs(x.imag()))<=d+eps&&abs(x.real())+abs(x.imag())<=d*h2+eps;}
 int find(Z x)const{
   if(!in(x))return 0;auto k=key(x);auto t=table.find(k);
   if(t==table.end()){cerr<<"unknown "<<x<<" "<<k<<endl;abort();}return t->second;
 }
 int pos(int i,int j){return (i+100)*1000+j+100;}
 int var(){return ++m;}
 void exactly(const V&q){
  for(int k:q)sat.add(k);sat.add(0);cl++;
  for(int i=0;i<q.size();i++)for(int j=0;j<i;j++)sat.clause(-q[i],-q[j]);
 }
 void init(double rad,double off,int depth,int d2,int opt){
   d=rad;a=off;dep=depth;dep2=d2;flags=opt;
   sat.set("quiet",1);sat.configure("sat");sat.clause(-1);
   for(int i=0;i<8;i++)u[i]=polar(1.,i*pi/4);
   for(int i=0;i<4;i++)v[i]=Z(a,1.)*u[2*i];
   for(int s:{0,1}){
     auto&g=T[s];double step=(s?1.:h2)*(flags&32?.5:1.);
     int l=s?dep2:dep;double t=step/h2;
     g={-d,0.,d};
     for(int j=-l;j<=l;j++)for(int k=-int(d/t+abs(j)*h2)-2;k<d/t+abs(j)*h2+2;k++){
        double b=k*t+j*step;
        if(abs(b)<d+eps&&(!(flags&1)||abs(k)+abs(j)<=l))g.push_back(b);
     }
     if(flags&2)for(int j=-l;j<=l;j++)for(int k:{-1,1})for(int h:{-1,1}){
       double b=j*t+h*d*(k<0?h2-1.:1.);if(abs(b)<d+eps)g.push_back(b);
     }
     if(flags&4)for(int k=0;k<4;k++){
       double b=d-dot(v[k],u[s]);if(abs(b)<d+eps)g.push_back(b),g.push_back(-b);
     }
     if(flags&8)for(int h:{-1,1})g.push_back(h*(h2-1.)*d);
     clean(g);
   }
   H[0]=(flags&16?T[1]:T[0]);H[1]=(flags&16?T[0]:T[1]);
   base={{0.,d,Z(d,d*(h2-1.)),Z(d/h2,d/h2)}};
   for(int i=0;i<4;i++)split(base,u[i],H[i%2]);
   for(auto&p:base){auto s=table.emplace(key(mid(p)),++n);assert(s.second);}
   m=n;sat.reserve(n);
   D h[2];
   for(int s:{0,1}){
     double L=s?h2:2.;
     auto add=[&](double x){x=remainder(x,L);h[s].push_back(x);h[s].push_back(-x);h[s].push_back(L-abs(x));};
     add(d);add(0);
     for(double x:H[1-s])add(x);
     for(double x:H[s])for(auto z:v){
       add(x-dot(z,u[s]));add(x-dot(conj(z),u[s]));
     }
     clean(h[s]);
   }
   sample={{0.,1.,Z(1.,1.)}};for(int i=0;i<4;i++)split(sample,u[i],h[i%2]);
 }
 struct Edge{int y,j,i,k,l;};
 vector<V>row;
 vector<vector<Edge>>arcs;
 void make(){
   for(auto&p:sample){
      Z r=mid(p);
      unordered_map<int,int>where;
      V ids;
      vector<ORB>coord;
      int h=ceil(d/2)+1;
      for(int i=-h;i<=h;i++)for(int j=-h;j<=h;j++){
        Z x=r+Z(2*i,2*j);
        if(in(x)){
         where.emplace(pos(i,j),ids.size());ids.push_back(find(x*u[7]));coord.emplace_back(i,j);
        }
      }
      vector<Edge>w;
      for(int j=0;j<4;j++){
        int b=lround(u[(2*j+2)&7].real()),c=lround(u[(2*j+2)&7].imag());
        for(int i=-h;i<=h;i++)for(int k=-h;k<=h;k++){
          Z x=r+Z(2*i,2*k);int y=find(x+v[j]);if(!y)continue;
          assert(abs(x+v[j]-(x+Z(2*b,2*c)+conj(Z(a,1.))*u[2*j]))<1e-8);
          auto id=[&](int i,int k){auto q=where.find(pos(i,k));return q==where.end()?-1:q->second;};
          int f=id(i,k),t=id(i+b,k+c);
          if(f<0&&t<0){sat.clause(-y);continue;}
          w.push_back({y,j,f,t,0});
        }
      }
      vector<V>choices;for(int k:ids)choices.push_back({k});
      for(auto&e:w){
        if(e.i<0)choices[e.k].push_back(e.y);
        else if(e.k<0)choices[e.i].push_back(e.y);
        else{
           int i=var(),k=var();e.l=i;
           choices[e.i].push_back(i);choices[e.k].push_back(k);
           exactly({-e.y,i,k});
        }
      }
      for(auto&q:choices)exactly(q);
      row.push_back(ids);arcs.push_back(w);
   }
 }
 void solve(int budget,string fn){
   sat.limit("conflicts",budget);
   auto r=sat.solve();
   cout<<d<<" "<<a<<" "<<dep<<" "<<dep2<<" "<<flags<<" "<<H[0].size()<<" "<<H[1].size()<<" "<<n<<" "<<sample.size()<<" "<<m<<" "<<cl<<" "<<r<<" "<<clock()/double(CLOCKS_PER_SEC)<<endl;
   if(r==10){
      ofstream f(fn);f<<setprecision(15)<<d<<" "<<a<<" "<<dep<<" "<<dep2<<" "<<flags<<" "<<n<<" "<<m<<endl;
      for(int i=2;i<=m;i++)f<<(sat.val(i)>0);f<<endl;
   }
 }
};
int main(int argc,char**argv){
 assert(argc>=8);D4 c;
 c.init(atof(argv[1]),atof(argv[2]),atoi(argv[3]),atoi(argv[4]),atoi(argv[5]));
 c.make();c.solve(atoi(argv[6]),argv[7]);
}
