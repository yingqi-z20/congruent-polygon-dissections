#include <cmath>
#include <algorithm>
#include <fstream>
#include <vector>
#include <iostream>
#include <queue>
#include <cassert>
using namespace std;
using ll=long long;
struct E{int a,b,w;};
struct D{int a,b,i,j;ll h;};
int main(int argc,char**argv){
 string base=argv[1];
 ifstream flags(base+".fg",ios::binary);
 int h[3];flags.read((char*)h,12);assert(flags);
 int m=h[2]+1;vector<int> rep(m);flags.read((char*)rep.data(),4*m);assert(flags);
 ifstream src(base+".raw",ios::binary);src.read((char*)h,8);assert(src);
 int p=h[1];
 ifstream sol(argv[2]);
 ll B;sol>>B;assert(sol);
 vector<ll> x(1,0);
 ll t;while(sol>>t)x.push_back(t);
 x.push_back(B);
 vector<ll> v(m);
 for(int j=0;j<m;j++){
   int k=rep[j];assert(abs(k)<x.size());
   v[j]=k>0?x[k]:-x[-k];
 }
 ifstream links(base+".links",ios::binary);
 vector<E> e;
 for(E u;links.read((char*)&u,sizeof u);){
  if(u.a>u.b)swap(u.a,u.b),u.w=-u.w;
  e.push_back(u);
 }
 sort(e.begin(),e.end(),[](E x,E y){return x.a==y.a?x.b<y.b:x.a<y.a;});
 vector<D> d;
 for(E u:e){
   if(d.empty()||d.back().a!=u.a||d.back().b!=u.b)d.push_back({u.a,u.b,0,0,0});
   auto&r=d.back();
   if(u.w>0){assert(!r.i);r.i=u.w;}
   else{assert(!r.j);r.j=-u.w;}
 }
 e.clear();e.shrink_to_fit();
 vector<int>deg(m),ids(m);
 for(int i=0;i<d.size();i++){
  auto&r=d[i];
  deg[r.a]++;deg[r.b]++;ids[r.a]^=i;ids[r.b]^=i;
 }
 queue<int> q;
 for(int i=0;i<m;i++)if(deg[i]==1)q.push(i);
 int done=0;
 while(!q.empty()){
   int a=q.front();q.pop();
   if(!deg[a])continue;
   assert(deg[a]==1);
   int j=ids[a];auto&r=d[j];int b=r.a^r.b^a;
   r.h=r.a==a?v[a]:-v[a];v[b]+=v[a];v[a]=0;
   --deg[a];--deg[b];ids[b]^=j;done++;
   if(deg[b]==1)q.push(b);
 }
 assert(done==d.size());
 for(int i=2;i<m;i++)assert(v[i]==0);
 vector<vector<int>> adj(p+1);
 for(int i=0;i<d.size();i++)adj[d[i].i].push_back(i),adj[d[i].j].push_back(i);
 vector<int>seen(p+1);
 vector<ll> y(p+1);
 q.push(0);seen[0]=1;
 while(!q.empty()){
   int i=q.front();q.pop();
   for(int j:adj[i]){
     auto&r=d[j];int k=r.i^r.j^i;
     ll z=y[i]+(i==r.i?-r.h:r.h);
     if(seen[k])assert(y[k]==z);
     else {seen[k]=1;y[k]=z;q.push(k);}
   }
 }
 for(int t:seen)assert(t);
 ll lo=B,hi=0;int bad=0;
 ofstream out(argv[3]);out<<B<<'\n';
 for(int i=1;i<=p;i++){
  lo=min(lo,y[i]);hi=max(hi,y[i]);bad+=y[i]<=0||y[i]>=B;out<<y[i]<<'\n';
 }
 cerr<<"integration bounds "<<lo<<" "<<hi<<"/"<<B<<" bad "<<bad<<endl;
}
