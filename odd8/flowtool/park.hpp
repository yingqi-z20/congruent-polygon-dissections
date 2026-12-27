// Exact rational recovery for a flow on a partition after the analytic search.
// The accepted output must subsequently pass geometric verification.
#include <vector>
#include <algorithm>
#include <numeric>
#include <fstream>
#include <iostream>
#include <queue>
#include <cassert>
#include <array>
#include <cmath>
#include <tuple>
using namespace std;
using ll=long long;
using ll2=__int128_t;
struct Elem{int i,j,x;};
struct Entry{int j;ll x;};
struct Row{
 vector<Entry> v;
 ll b=0;
 int pivot=-1;
};
using Key=tuple<int,int,int,int,int>;
const ll MAXABS=1LL<<55;
ll safe(ll2 x){if(x<-MAXABS||x>MAXABS)throw runtime_error("range");return ll(x);}
struct Solver{
 int M,N,n;
 vector<int> rep;
 vector<vector<int>> C;
 vector<Row> R;
 vector<ll> X;
 ll B;
 vector<int>order;
 priority_queue<Key,vector<Key>,greater<Key>> heap;
 int costcap=300;
 ll nz=0,head=0;
 int maxwidth=0;
 struct Event{int i,k;ll u;};
 vector<Event> ops;
 int nr0=0;

 void read(string path){
   ifstream inp(path,ios::binary);
   int d[3];inp.read((char*)d,sizeof d); assert(inp.good());
   M=d[0];N=d[1];n=d[2];
   rep.resize(n+1);inp.read((char*)rep.data(),sizeof(int)*(n+1));
   X.resize(N+1); R.resize(M); C.resize(N+1);
   ifstream sol(path+".sol");
   for(int j=1;j<=N;j++){
     double x;sol>>x;assert(sol);X[j]=llround(x*B);
   }
   Elem t;
   while(inp.read((char*)&t,sizeof t)){
     auto&r=R[t.i];
     if(!t.j){r.b-=t.x*(B/2);continue;}
     r.b-=t.x*X[t.j];
     auto it=find_if(r.v.begin(),r.v.end(),[&](Entry u){return u.j==t.j;});
     if(it==r.v.end())r.v.push_back({t.j,t.x});else it->x+=t.x;
   }
   for(int i=0;i<M;i++){
     auto&r=R[i];
     r.v.erase(remove_if(r.v.begin(),r.v.end(),[](Entry e){return e.x==0;}),r.v.end());
     sort(r.v.begin(),r.v.end(),[](Entry a,Entry b){return a.j<b.j;});
     for(auto e:r.v)C[e.j].push_back(i);
     nz+=r.v.size();
     head=max(head,abs(r.b));
   }
   cerr<<"matrix "<<M<<" x "<<N<<" starts nz="<<nz<<" residual="<<head<<endl;
 }
 void unlink(int j,int i){
   auto &c=C[j];
   auto it=find(c.begin(),c.end(),i);assert(it!=c.end());
   *it=c.back();c.pop_back();
 }
 void push(int i){
   auto&r=R[i];
   if(r.pivot>=0)return;
   int w=r.v.size();
   if(w==0){if(r.pivot<0){nr0++;r.pivot=0;}return;}
   maxwidth=max(maxwidth,w);
   int col=INT32_MAX,p=0;ll g=0;
   for(auto e:r.v){
     if(abs(e.x)==1&&(int(C[e.j].size())<col)){col=C[e.j].size();p=e.j;if(col==1)break;}
     if(!p)g=gcd(g,abs(e.x));
   }
   if(!p)return;
   int cost=int(min(1LL*(w-1)*(col-1),ll(INT32_MAX)));
   if(cost<=costcap||w<=2)heap.emplace(cost,w,col,p,i);
 }
 void pivot(int i,int j){
   Row&r=R[i];
   ll a=0;
   for(auto e:r.v){
     if(e.j==j)a=e.x;
     unlink(e.j,i);
   }
   assert(abs(a)==1);
   r.pivot=j;
   order.push_back(i);
   nz-=r.v.size();
   vector<int> adj=C[j];
   vector<Entry> w;
   for(int k:adj){
     auto&t=R[k];
     ll u=0;
     for(auto e:t.v)if(e.j==j)u=e.x*a;
     assert(u!=0);
     ops.push_back({i,k,u});
     t.b=safe((ll2)t.b-(ll2)u*r.b);
     w.clear();w.reserve(t.v.size()+r.v.size());
     size_t l=0,m=0;
     while(l<t.v.size()||m<r.v.size()){
       if(m==r.v.size()||(l<t.v.size()&&t.v[l].j<r.v[m].j))w.push_back(t.v[l++]);
       else if(l==t.v.size()||r.v[m].j<t.v[l].j){
         auto e=r.v[m++];w.push_back({e.j,safe(-(ll2)u*e.x)});C[e.j].push_back(k);
       }else{
         auto e=t.v[l++];ll a=safe((ll2)e.x-(ll2)u*r.v[m++].x);
         if(a)w.push_back({e.j,a});else unlink(e.j,k);
       }
     }
     nz-=(ll)t.v.size()-(ll)w.size();t.v.swap(w);push(k);
   }
   for(auto e:r.v)if(C[e.j].size()==1)push(C[e.j][0]);
 }
 void reset(){
   heap={};for(int i=0;i<M;i++)push(i);
 }
 void run(){
   reset();
   while(!heap.empty()){
     auto [cost,w,col,j,i]=heap.top();heap.pop();
     auto&r=R[i];
     if(r.pivot>=0)continue;
     bool ok=col==int(C[j].size())&&w==(int)r.v.size();
     if(ok){
       ok=false;for(auto e:r.v)if(e.j==j&&abs(e.x)==1)ok=true;
     }
     if(!ok){push(i);continue;}
     pivot(i,j);
     if(order.size()%100000==0)cerr<<"pivots "<<order.size()<<" nz="<<nz<<" maxwidth="<<maxwidth<<" heap="<<heap.size()<<endl;
     if(heap.size()>3ull*M)reset();
   }
   int m=0;ll b=0;
   for(auto&r:R)if(r.pivot==-1){m++;b+=r.b!=0;}
   cerr<<"pivots "<<order.size()<<" nz="<<nz<<" maxwidth="<<maxwidth<<" left="<<m<<" rhs="<<b<<" empty="<<nr0<<" ops="<<ops.size()<<endl;

 }
};

struct Save:Solver{
 void serialize(const string &path){
   ofstream f(path,ios::binary);
   auto var=[&](auto x){f.write((char*)&x,sizeof x);};
   var(M);var(N);var(B);var(int(order.size()));
   f.write((char*)order.data(),4*order.size());f.write((char*)X.data(),8*X.size());
   for(auto&r:R){
     var(r.pivot);var(r.b);var(int(r.v.size()));
     for(auto e:r.v){var(e.j);var(e.x);}
   }
   assert(f.good());
 }
 void loadbin(const string&path){
   ifstream f(path,ios::binary);
   auto var=[&](auto&x){f.read((char*)&x,sizeof x);};
   int t;
   var(M);var(N);var(B);var(t);
   order.resize(t);X.resize(N+1);C.resize(N+1);R.resize(M);
   f.read((char*)order.data(),4*t);f.read((char*)X.data(),8*X.size());
   int sz=0;
   for(int i=0;i<M;i++){
     auto&r=R[i];
     var(r.pivot);var(r.b);var(t);r.v.resize(t);
     for(auto&e:r.v){var(e.j);var(e.x);}
     if(r.pivot<0){for(auto e:r.v)C[e.j].push_back(i);nz+=t;sz++;}
   }
   assert(f.good());cerr<<"loaded "<<sz<<" x "<<N<<" nz "<<nz<<endl;
 }
};

struct Thin:Save{
 vector<char> keep;
 vector<vector<Entry>> held;
 void drop(vector<char>& keep){
   for(int j=1;j<=N;j++)if(!keep[j])C[j].clear();
   held.resize(M);
   for(int i=0;i<M;i++)if(R[i].pivot<0){
     auto&r=R[i];
     nz-=r.v.size();
     int k=0;
     for(auto e:r.v)if(keep[e.j])r.v[k++]=e;else held[i].push_back(e);
     r.v.resize(k);nz+=r.v.size();
   }
 }
 void thin(int target,int floor,int exponent=0){
   vector<int> cols,ctr(M),deg(M);
   int m=0;
   for(int i=0;i<M;i++)if(R[i].pivot<0){m++;deg[i]=R[i].v.size();}
   for(int j=1;j<=N;j++)if(!C[j].empty())cols.push_back(j);
   int a=cols.size();
   vector<double> priority(N+1);
   mt19937_64 gen(151496);
   uniform_real_distribution<double>rnd;
   for(int j:cols){
     double z=0;
     for(int i:C[j])z+=1./deg[i];
     priority[j]=log(double(C[j].size()))+.025*rnd(gen)-exponent*.1*log(z);
   }
   sort(cols.begin(),cols.end(),[&](int a,int b){return priority[a]<priority[b];});
   keep.assign(N+1,0);int k=0;
   for(int j:cols){
     bool ok=k*100<target*m;
     if(!ok)for(int i:C[j])if(ctr[i]<floor){ok=true;break;}
     if(!ok)continue;
     keep[j]=1;k++;
     for(int i:C[j])ctr[i]++;
   }
   cerr<<"thin left "<<m<<" x "<<a<<" -> "<<k<<endl;
   drop(keep);
 }
};
