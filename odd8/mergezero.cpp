// Candidate generation only. A final certificate must be checked without any hashing.
#include <iostream>
#include <algorithm>
#include <vector>
#include <numeric>
#include <unordered_map>
#include <random>
#include <array>
#include <cassert>
#include <fstream>
using namespace std;
struct Elem {int i,j,v;};
struct Dsu {
 int n,delta=0,nzero=0;vector<int> parent;
 Dsu(int k):n(k),parent(k+1){iota(parent.begin(),parent.end(),0);}
 int root(int x){if(x<0)return -root(-x);return parent[x]==x?x:parent[x]=root(parent[x]);}
 void unite(int a,int b){
    a=root(a);b=root(b);
    if(a==b)return;
    if(abs(a)<abs(b))swap(a,b);
    if(a==-b)b=0;
    if(a<0)a=-a,b=-b;
    if(a==1)throw runtime_error("inconsistent zero");
    parent[a]=b;delta++;nzero+=abs(b)==1;
 }
};
using Rows=vector<vector<int>>;
struct Component {
 Dsu& d;
 int N;
 vector<int> start,v;
 Component(Dsu&D):d(D),N(D.n){}
 void build(const Rows&rows){
   start.assign(2*N+2,0);
   for(auto&r:rows)for(int x:r)start[x+N+1]+=int(r.size())-1;
   partial_sum(start.begin(),start.end(),start.begin());
   v.resize(start.back());
   auto ptr=start;
   for(auto&r:rows)for(auto x=r.begin();x!=r.end();++x)for(auto y=r.begin();y!=r.end();++y)
     if(x!=y)v[ptr[N+*x]++]=N-(*y);
 }
 // The transpose at x is obtained by negating all outgoing neighbours at -x.
 void scc(){
   vector<int> color(2*N+1,0),order;
   vector<pair<int,int>> todo;
   for(int i=0;i<=2*N;i++)if(!color[i]&&start[i]<start[i+1]){
      color[i]=1;todo.emplace_back(i,start[i]);
      while(!todo.empty()){
        int x=todo.back().first,j=todo.back().second;
        if(j==start[x+1]){order.push_back(x);todo.pop_back();continue;}
        int y=v[j];todo.back().second++;
        if(!color[y]){color[y]=1;todo.emplace_back(y,start[y]);}
      }
   }
   fill(color.begin(),color.end(),0);
   for(auto t=order.rbegin();t!=order.rend();++t)if(!color[*t]){
      color[*t]=1;todo.emplace_back(*t,start[2*N-*t]);
      while(!todo.empty()){
         int x=todo.back().first,j=todo.back().second;
         if(j==start[2*N-x+1]){todo.pop_back();continue;}
         int y=2*N-v[j];todo.back().second++;
         if(!color[y]){color[y]=1;d.unite(*t-N,y-N);todo.emplace_back(y,start[2*N-y]);}
      }
   }
 }
};
int main(int argc,char**argv){
 if(argc<3)return 2;
 ifstream f(argv[1],ios::binary);int M,N;f.read((char*)&M,4);f.read((char*)&N,4);assert(f.good());
 Dsu d(N+1);
 Rows rows(M);Elem t;
 while(f.read((char*)&t,sizeof t))if(t.j){assert(t.v==1&&t.j<=N);rows[t.i].push_back(t.j+1);}
 cerr<<"input "<<M<<" x "<<N<<endl;
 if(argc>3){ifstream z(argv[3]);int x;while(z>>x)d.unite(abs(x)+1,x>0?1:-1);}
 mt19937_64 gen(20261227);
 vector<uint64_t> tags(2*d.n+1);for(auto&x:tags)x=gen();
 auto tag=[&](int x){return tags[x+d.n];};
 auto resolve=[&](vector<int>&r){
    int w=0;
    for(int e:r){int x=d.root(e);if(x!=1)r[w++]=x;}
    r.resize(w);if(!w)throw runtime_error("empty");
    if(w==1){d.unite(r[0],-1);return true;}
    if(w==2){d.unite(r[0],-r[1]);return true;}
    for(int i=0;i<w;i++)if(r[i]==-1){
      for(int j=0;j<w;j++)if(j!=i)d.unite(r[j],1);
      return true;
    }
    for(int i=0;i<w;i++)for(int j=0;j<i;j++)if(r[i]==-r[j]){
      for(int k=0;k<w;k++)if(i!=k&&j!=k)d.unite(r[k],1);
      return true;
    }
    return false;
 };
 int fast=getenv("FAST")?atoi(getenv("FAST")):0;
 bool ready=false;
 for(int it=0;;it++){
   d.delta=0;
   int w=0;
   for(int i=0;i<rows.size();i++)if(!resolve(rows[i])){if(w!=i)rows[w].swap(rows[i]);w++;}
   rows.resize(w);
   int base=d.delta;
   if(ready){
     if(d.delta>0)continue;
     break;
   }
   {
      unordered_map<uint64_t,int> full;full.reserve(rows.size()*2);
      w=0;
      for(int i=0;i<rows.size();i++){
         auto&r=rows[i];uint64_t h=0;for(int&x:r){x=d.root(x);h+=tag(x);}
         if(full.emplace(h,1).second){if(w!=i)rows[w].swap(rows[i]);w++;}
      }
      rows.resize(w);
      unordered_map<uint64_t,int> short1;short1.reserve(rows.size()*3);
      for(auto&r:rows){
         uint64_t h=0;for(int x:r)h+=tag(x);
         for(int x:r){
           uint64_t key=h-tag(x);
           if(full.count(key))d.unite(x,1);
           auto p=short1.emplace(key,x);
           if(!p.second)d.unite(x,p.first->second);
         }
      }
   }
   int sec=d.delta;
   if(!d.delta||(fast&&it>=fast)){
      Component g(d);g.build(rows);g.scc();
   }
   cerr<<"iter "<<it<<" rows "<<rows.size()<<" merge "<<base<<" "<<sec-base<<" "<<d.delta-sec<<" zero "<<d.nzero<<endl;
   if(!d.delta)break;
   if(fast&&it>=fast)ready=true;
 }
 vector<int> name(N+2),repr(N+1);
 int n=0;
 for(int i=1;i<=N;i++){
   int x=d.root(i+1);
   if(abs(x)>1&&!name[abs(x)])name[abs(x)]=++n;
 }
 name[1]=n+1;
 auto signedname=[&](int x){x=d.root(x);return x<0?-name[-x]:name[x];};
 int zero=0,one=0;
 for(int i=1;i<=N;i++){
   repr[i]=signedname(i+1);
   zero+=repr[i]==n+1;one+=repr[i]==-n-1;
 }
 cerr<<"reduced "<<rows.size()<<" x "<<n<<" zero/one "<<zero<<" "<<one<<endl;
 ofstream out(argv[2],ios::binary);
 int dims[]={int(rows.size()),n,N};out.write((char*)dims,12);out.write((char*)repr.data(),4*(N+1));
 for(int i=0;i<rows.size();i++){
   int b=2;
   for(int u:rows[i]){
     int x=signedname(u);
     if(!x){b--;continue;}
     assert(abs(x)<=n);
     Elem e={i,abs(x),x>0?1:-1};out.write((char*)&e,sizeof e);
     if(x<0)b-=2;
   }
   if(b){Elem e={i,0,-b};out.write((char*)&e,sizeof e);}
 }
}
