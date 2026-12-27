#pragma once
// Try finite balls to reject proposed parameters of a two-orbit proof.
// Coordinates and strictness margins here are diagnostic, never proofs.
#include <algorithm>
#include <cstdio>
#include <complex>
#include <vector>
#include <queue>
#include <cmath>
#include <cstdint>
#include <unordered_map>
#include <cstdlib>
#include <random>
#include <cassert>
using namespace std;
using Z=complex<double>;
const double pi=acos(-1.);
struct Flow{
 struct Edge{int to,cap,back;};
 vector<vector<Edge>> adj;
 vector<int>d,prog;
 Flow(int n):adj(n),d(n),prog(n){}
 void add(int x,int y,int c){
   int a=adj[x].size(),b=adj[y].size();
   adj[x].push_back({y,c,b});adj[y].push_back({x,0,a});
 }
 bool bfs(int x,int y){
   fill(d.begin(),d.end(),-1);d[x]=0;
   queue<int>q;q.push(x);
   while(!q.empty()){
     int u=q.front();q.pop();
     if(u==y)return true;
     for(Edge e:adj[u])if(e.cap&&d[e.to]<0)d[e.to]=d[u]+1,q.push(e.to);
   }
   return d[y]>=0;
 }
 int dfs(int u,int y,int v){
   if(u==y)return v;
   int f=v;
   for(int& j=prog[u];j<(int)adj[u].size();j++){
     Edge &e=adj[u][j];
     if(e.cap&&d[e.to]==d[u]+1){
        int g=dfs(e.to,y,min(f,e.cap));
        e.cap-=g;adj[e.to][e.back].cap+=g;
        f-=g;
        if(!f)break;
     }
   }
   return v-f;
 }
 int maxflow(int x,int y){
   int z=0;while(bfs(x,y)){
     fill(prog.begin(),prog.end(),0);
     z+=dfs(x,y,1000000000);
   }
   return z;
 }
};
// Shared finite Hall test for layered translation graphs.
struct Layers{
 int p,q,need=2;
 vector<Z> dirs;
 vector<int> hue,end;
 vector<vector<int>> groups;
 void initLayers(int a,int b){
   p=a;q=b;groups.assign(p+q,{});dirs.clear();hue.clear();end.clear();
 }
 void edge(Z z,int h,int e){
   groups[h].push_back(dirs.size());groups[p+e].push_back(dirs.size());
   dirs.push_back(z);hue.push_back(h);end.push_back(p+e);
 }
 virtual bool valid(Z z,int g)const=0;
 struct Vertex{Z z;int g,d,deg;};
 struct Key{int x,y,g; bool operator==(Key o)const{return x==o.x&&y==o.y&&g==o.g;}};
 struct Hash{size_t operator()(Key a)const{return (unsigned)a.x*78212397u+(unsigned)a.y*4538233u+a.g;}};
 vector<Vertex>nodes;
 unordered_map<Key,int,Hash> m;
 vector<pair<int,int>> edges;
 int add(Z z,int g,int d){
   Key k{int(lround(z.real()*1e8)),int(lround(z.imag()*1e8)),g};
   for(int dx=-1;dx<=1;dx++)for(int dy=-1;dy<=1;dy++){
     auto h=m.find({k.x+dx,k.y+dy,g});if(h!=m.end()&&abs(nodes[h->second].z-z)<1e-9)return h->second;
   }
   auto r=m.emplace(k,nodes.size());
   if(r.second)nodes.push_back({z,g,d,0});
   return r.first->second;
 }
 int check(Z z,int g,int h,int margin=100,int cap=50000){
   m.clear();nodes.clear();edges.clear();
   add(z,g,0);
   for(int j=0;j<(int)nodes.size();j++){
     if(j>=cap){h=nodes[j].d;break;}
     auto x=nodes[j];
     if(x.d>=h)break;
     for(int i:groups[x.g]){
       if(x.g>=p){
         Z a=x.z-dirs[i];
         if(!valid(a,hue[i]))continue;
         int k=add(a,hue[i],x.d+1);
         if(j<k)edges.push_back({k,j});
       }else{
         Z a=x.z+dirs[i];
         if(!valid(a,end[i]))continue;
         int k=add(a,end[i],x.d+1);
         if(j<k)edges.push_back({j,k});
       }
       nodes[j].deg++;
     }
     if(nodes[j].deg<need)return -1-nodes[j].deg;
   }
   if(!margin)return nodes.size();
   for(int r=0;r<2;r++){
     int count=nodes.size();Flow f(count+2);
     int req=0;
     for(int j=0;j<count;j++){
       auto t=nodes[j];
       if((t.g>=p)==r){
         if(t.d<h){f.add(count,j,margin-(need==2?t.deg:0));req+=margin-(need==2?t.deg:0);}
       }else{
         f.add(j,count+1,margin-(need==2&&t.d<h?t.deg:0));
       }
     }
     for(auto [u,w]:edges)if(r)f.add(w,u,margin);else f.add(u,w,margin);
     int ans=f.maxflow(count,count+1);
     if(ans<req){
       if(getenv("DETAIL")){
         int nl=0,nr=0,total=0,dl=0,dr=0;
         for(int j=0;j<count;j++)if(f.d[j]>=0){
           auto t=nodes[j];
           if((t.g>=p)==r)nl++,dl+=t.deg;
           else nr++,dr+=t.d<h?t.deg:0;
           if(total++<16&&getenv("POINTS"))fprintf(stderr," %+.8f %+.8f g=%d d=%d degree=%d\n",t.z.real(),t.z.imag(),t.g,t.d,t.deg);
         }
         fprintf(stderr,"short=%d size=%d ball=%d edges=%zu S=%d d=%d N=%d d=%d\n",req-ans,count,h,edges.size(),nl,dl,nr,dr);
       }
       return -3-r;
     }
   }
   return nodes.size();
 }
};
