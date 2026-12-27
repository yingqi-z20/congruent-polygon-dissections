#include <algorithm>
#include <cassert>
#include <cmath>
#include <complex>
#include <numeric>
#include <iostream>
#include <fstream>
#include <iomanip>
#include <random>
#include <sstream>
#include <vector>
#include <unordered_map>
#include "cadical.hpp"
using namespace std;
using Z=complex<double>;using V=vector<int>;
constexpr double pi=3.14159265358979323846;
using Hash=uint64_t;
Hash hashp(Z x){return llround(x.real()*1.e7)*10000000007ull+llround(x.imag()*1.e7);}
struct Model{
 int n=8,m,hr,hs,kr,ks,p;
 vector<Z>U;V H,K,G,S,Y;
 Z T,z,N;
 int mul(int i,int j)const{return ((i+j*(i<m?1:-1)+2*m)%m)+((i<m)==(j<m)?0:m);}
 Z act(int i,Z x)const{return U[i%m]*(i<m?x:conj(x));}
 V group(int a,int s)const{
   V v;for(int i=0;i<m;i+=m/a){v.push_back(i);if(s>=0)v.push_back(m+(s+i)%m);}return v;
 }
 V reps(const V&h)const{
   V seen(2*m),ans;for(int i:G)if(!seen[i]){ans.push_back(i);for(int j:h)seen[mul(j,i)]=1;}return ans;
 }
 bool init(int a,int b,int c,int d,int e,int f,double t,double w,double s){
    m=a;hr=b;hs=c;kr=d;ks=e;p=f;assert(m%hr==0&&m%kr==0);
    for(int i=0;i<m;i++)U.push_back(polar(1.,2*pi*i/m));
    H=group(hr,hs);K=group(kr,ks);V seen(2*m);G={0};seen[0]=1;
    for(int j=0;j<G.size();j++)for(auto* g:{&H,&K})for(int r:*g){
      int i=mul(r,G[j]);if(!seen[i])G.push_back(i),seen[i]=1;
    }
    S=reps(H);Y=reps(K);T=polar(1.,t*pi/12);z=polar(s,w*pi/12);N=polar(1.,-p*pi/8);
    return true;
 }
 bool in(Z x)const{
    x*=N;double a=abs(x.real()),b=abs(x.imag());return max(a,b)<1.&&a+b<sqrt(2.);
 }
 bool core(Z x)const{for(int j:G)if(!in(act(j,x)))return false;return true;}
 struct SAT{
    const Model&M;
    CaDiCaL::Solver sat;
    struct Node{Z x;int d;bool full;};
    vector<Node>nodes;
    unordered_map<Hash,int>colors,edges;
    int n=0;
    SAT(const Model&g):M(g){sat.set("quiet",1);sat.configure("sat");nodes.push_back({});}
    int color(Z x,int d){
      Hash h=hashp(x);auto p=colors.find(h);
      if(p!=colors.end())return p->second;
      int j=nodes.size();int v=++n;
      bool a=M.core(x);nodes.push_back({x,d,a});vars.push_back(v);
      for(int i:M.G){auto b=colors.emplace(hashp(M.act(i,x)),j);assert(b.second||b.first->second==j);}
      if(!a)sat.clause(-v);
      return j;
    }
    V vars{0};
    int edge(Z q,int d){
      auto t=edges.emplace(hashp(q),0);if(!t.second)return t.first->second;
      Z y=q*M.T+M.z;
      if(!M.in(y))return 0;
      int i=color(q,d);if(!nodes[i].full)return 0;
      int j=color(y,d);if(i==j)return 0;
      int v=++n;t.first->second=v;
      sat.clause(-v,vars[i]);sat.clause(-v,-vars[j]);return v;
    }
    void exactly(const V&x){
      for(int k:x)sat.add(k);sat.add(0);
      for(int i=0;i<x.size();i++)for(int j=0;j<i;j++)sat.clause(-x[i],-x[j]);
    }
    int solve(Z x,int dep,int cap,int budget){
      color(x,0);
      for(int i=1;i<nodes.size()&&i<=cap;i++){
        auto [a,d,ok]=nodes[i];if(d>=dep)break;
        if(ok)for(int g:M.S){
          V q{-vars[i]};Z y=M.act(g,a);
          for(int h:M.H)if(int k=edge(M.act(h,y),d+1))q.push_back(k);
          exactly(q);
        }
        for(int g:M.Y){
          Z y=M.act(g,a);if(!M.in(y))continue;
          V q{vars[i]};
          for(int h:M.K)if(int k=edge((M.act(h,y)-M.z)*conj(M.T),d+1))q.push_back(k);
          exactly(q);
        }
      }
      sat.limit("conflicts",budget);return sat.solve();
    }
 };
};
int main(int argc,char**argv){
 int dep=atoi(argv[1]),cap=atoi(argv[2]),budget=atoi(argv[3]),nt=atoi(argv[4]);string line;
 int jobs=0,pass=0;
 while(getline(cin,line)){
    Model M;int m,h,s,k,j,p;double t,w,r;
    istringstream in(line);in>>m>>h>>s>>k>>j>>p>>t>>w>>r;
    M.init(m,h,s,k,j,p,t,w,r);
    int test=0,maxn=0,unknown=0;
    for(int q=0;q<nt;q++){
      double a[]={.999911,-.999912,.000311,-.75173,.35331,-.514617,.69143,.9872,-.991475,.853343};
      auto ang=pi/8*(a[q%10]+p);double dist=q<8?.99941:q<10?.98725:.90321;
      Z x=polar(dist/cos(ang-p*pi/8),ang);
      Model::SAT sat(M);int b=sat.solve(x,dep,cap,budget);
      if(b==20)break;test++;maxn=max(maxn,int(sat.nodes.size()));unknown+=!b;
    }
    jobs++;if(test==nt){cout<<line<<" "<<maxn<<" "<<unknown<<endl;pass++;}
 }
 cerr<<"pass "<<pass<<" of "<<jobs<<endl;
}
