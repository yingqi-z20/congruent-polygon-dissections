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
   if(w==0){if(r.b)throw runtime_error("inconsistent");r.pivot=0;return;}
   maxwidth=max(maxwidth,w);
   int col=INT32_MAX,p=0;ll g=0;
   for(auto e:r.v){
     if(abs(e.x)==1&&(int(C[e.j].size())<col)){col=C[e.j].size();p=e.j;if(col==1)break;}
     if(!p)g=gcd(g,abs(e.x));
   }
   if(!p){
     if(g<=1)return;
     if(r.b%g){
      ll step=g/gcd(g,abs(r.b));
      cerr<<"scale "<<step<<" at "<<i<<" b="<<r.b<<endl;
      B=safe((ll2)step*B);
      for(auto&t:R)t.b=safe((ll2)step*t.b);
      for(auto&x:X)x=safe((ll2)step*x);
     }
     r.b/=g;for(auto& e:r.v)e.x/=g;
     push(i);return;
   }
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
   cerr<<"pivots "<<order.size()<<" nz="<<nz<<" maxwidth="<<maxwidth<<" left="<<m<<" rhs="<<b<<endl;
   if(b)throw runtime_error("incomplete");
 }
};

#include <map>
#include <unordered_map>
#include <random>
#include <stdexcept>
struct FlagPivot:Solver{
 vector<ll> dx,bias;
 int cutpoint=-1;
 bool last(){
  const Row* pick=nullptr;
  for(const auto&r:R)if(r.pivot==-1&&!r.v.empty()){pick=&r;break;}
  if(!pick)return true;
  const auto&r=*pick;if(r.v.size()>1000)return false;
  ll best=MAXABS;int i=-1,j=-1;ll u=0,v=0;
  for(auto a:r.v)for(auto b:r.v)if(a.j!=b.j){
   if(r.b%gcd(abs(a.x),abs(b.x)))continue;
   ll x=0,y=0;
   ll bound=min(min(100000LL,abs(a.x)),best);
   for(ll l=0;l<=bound;l++){
    for(int s:{-1,1}){
     y=l*s;
     ll z=safe((ll2)r.b-(ll2)b.x*y);
     if(z%a.x)continue;
     x=z/a.x;
     ll g=max(abs(x),abs(y));
     if(g<best)best=g,i=a.j,j=b.j,u=x,v=y;
    }
   }
  }
  if(i==-1)return false;
  dx.assign(N+1,0);dx[i]=u;dx[j]=v;
  for(auto&r:R)if(r.pivot==-1){
   ll2 sum=0;
   for(auto e:r.v)sum+=(ll2)e.x*dx[e.j];
   if(sum!=r.b){dx.clear();return false;}
  }
  cerr<<"rank one completed "<<i<<" "<<u<<" "<<j<<" "<<v<<endl;
  return true;
 }
 void finishflags(string dest){
   if(dx.empty())dx.resize(N+1);
   for(int k=order.size()-1;k>=0;k--){
     if(k+1==cutpoint){
       for(int j=1;j<=N;j++)dx[j]+=bias[j];
     }
     auto&r=R[order[k]];ll2 h=r.b;int s=0;
     for(auto e:r.v){
       h-=(ll2)e.x*dx[e.j];
       if(e.j==r.pivot)s=e.x;
     }
     assert(abs(s)==1);
     dx[r.pivot]=safe(s*h);
   }
   ll low=B,hi=0,adj=0;
   for(int k=1;k<=N;k++){
     X[k]+=dx[k];low=min(low,X[k]);hi=max(hi,X[k]);adj=max(adj,abs(dx[k]));
   }
   cerr<<"max adjustment "<<adj<<" bounds ["<<low<<","<<hi<<"]/"<<B<<endl;
   ofstream out(dest);
   out<<B<<"\n";
   for(int k=1;k<=N;k++)out<<X[k]<<"\n";
 }
 bool pass(int cap){
  costcap=cap;
  try{run();return true;}
  catch(runtime_error&e){if(string(e.what())!="incomplete")throw;}
  return false;
 }
 void counts(){
  map<int,int> cols,rows;
  ll maxb=0,maxa=0;
  for(int j=1;j<=N;++j)if(!C[j].empty())++cols[C[j].size()];
  for(auto&r:R)if(r.pivot==-1){
   ++rows[r.v.size()];maxb=max(maxb,abs(r.b));for(auto&e:r.v)maxa=max(maxa,abs(e.x));
  }
  int count=0;
  cerr<<"sizes:";for(auto [w,c]:cols){if(w<=40)cerr<<" "<<w<<":"<<c;count+=c;}
  cerr<<" total "<<count<<" max degree "<<cols.rbegin()->first<<" maxa "<<maxa<<" maxb "<<maxb<<endl;
  cerr<<"rows:";int shown=0;for(auto [w,c]:rows)if(++shown<25)cerr<<" "<<w<<":"<<c;
  cerr<<endl;
 }
 void drop(vector<char> keep){
  int rem=0;
  for(int j=1;j<=N;++j)if(!keep[j]&&!C[j].empty()){++rem;C[j].clear();}
  for(auto&r:R)if(r.pivot==-1){
   nz-=r.v.size();
   r.v.erase(remove_if(r.v.begin(),r.v.end(),[&](Entry e){return !keep[e.j];}),r.v.end());
   nz+=r.v.size();
  }
  cerr<<"froze "<<rem<<" free variables"<<endl;
 }
 void prune(){
  // Group proportional columns. Probabilistic search, output separately verified.
  mt19937_64 gen(14088533);
  vector<uint64_t> h(N+1);
  for(auto&r:R)if(r.pivot==-1){
   uint64_t x=gen();
   for(auto e:r.v)h[e.j]+=x*uint64_t(e.x);
  }
  vector<char> keep(N+1,0);
  unordered_map<uint64_t,int> first;
  for(int j=1;j<=N;++j)if(!C[j].empty()){
   uint64_t key=min(h[j],-h[j]);
   if(first.emplace(key,j).second)keep[j]=1;
  }
  drop(keep);
 }
 void basis(int extra){
  vector<int> ids;
  for(int i=0;i<M;++i)if(R[i].pivot==-1)ids.push_back(i);
  vector<int> cols;
  for(int j=1;j<=N;++j)if(!C[j].empty())cols.push_back(j);
  sort(cols.begin(),cols.end(),[&](int a,int b){return C[a].size()<C[b].size();});
  int nb=(ids.size()+63)/64;
  vector<uint64_t> work(nb*(cols.size()+1));
  vector<int> idx(ids.size(),0);
  vector<int> pack(N+1,-1);
  for(int i=0;i<cols.size();i++)pack[cols[i]]=i;
  for(int i=0;i<ids.size();++i)for(auto e:R[ids[i]].v)
   if(e.x&1)work[nb*pack[e.j]+i/64]^=1ULL<<(i%64);
  vector<char> keep(N+1);
  int rank=0;
  for(int j:cols){
   auto u=work.data()+pack[j]*nb;
   for(int p=0;p<nb;){
    if(!u[p]){++p;continue;}
    int i=p*64+__builtin_ctzll(u[p]);
    if(!idx[i]){idx[i]=j;keep[j]=1;++rank;break;}
    auto v=work.data()+pack[idx[i]]*nb;
    for(int q=p;q<nb;++q)u[q]^=v[q];
   }
  }
  cerr<<"binary rank "<<rank<<" / "<<ids.size()<<endl;
  vector<uint64_t> pos(nb*(cols.size()+1)),neg(nb*(cols.size()+1));
  fill(idx.begin(),idx.end(),0);
  for(int i=0;i<ids.size();++i)for(auto e:R[ids[i]].v){
   int a=(e.x%3+3)%3;
   if(a)(a==1?pos:neg)[nb*pack[e.j]+i/64]^=1ULL<<(i%64);
  }
  int r3=0;
  for(int j:cols){
   auto u=pos.data()+pack[j]*nb;
   auto w=neg.data()+pack[j]*nb;
   for(int p=0;p<nb;){
    if(!(u[p]|w[p])){++p;continue;}
    int i=p*64+__builtin_ctzll(u[p]|w[p]);
    if(!idx[i]){idx[i]=j;keep[j]=1;++r3;break;}
    auto a=pos.data()+pack[idx[i]]*nb;
    auto b=neg.data()+pack[idx[i]]*nb;
    if(((a[p]^u[p])>>(i%64))&1)swap(a,b);
    for(int q=p;q<nb;++q){
     auto l=u[q],r=w[q],x=a[q],y=b[q];
     auto z=~(l|r),h=~(x|y);
     u[q]=(l&h)|(z&y)|(r&x);
     w[q]=(r&h)|(z&x)|(l&y);
    }
   }
  }
  cerr<<"ternary rank "<<r3<<" combined "<<count(keep.begin(),keep.end(),char(1))<<endl;
  mt19937_64 gen(1683521);
  shuffle(cols.begin(),cols.end(),gen);
  for(int j:cols)if(!keep[j]&&extra>0)keep[j]=1,--extra;
  drop(keep);
 }
};
struct Balanced:FlagPivot{
 void minimize(){
  // Use the free columns to distribute the final adjustment over many coordinates.
  vector<int> ids;
  for(int i=0;i<M;i++)if(R[i].pivot==-1)ids.push_back(i);
  int m=ids.size();
  if(m<=1||m>4500)return;
  using Pair=pair<int,double>;
  vector<int> cols;
  vector<int> pack(N+1,-1);
  for(int j=1;j<=N;j++)if(!C[j].empty())pack[j]=cols.size(),cols.push_back(j);
  int n=cols.size();
  vector<int>ptr(n+1);
  for(int j=0;j<n;j++)ptr[j+1]=ptr[j]+C[cols[j]].size();
  vector<Pair> entries(ptr[n]);auto cur=ptr;
  for(int i=0;i<m;i++)for(auto e:R[ids[i]].v){
   int t=pack[e.j];
   assert(t>=0);
   entries[cur[t]++]={i,e.x};
  }
  vector<double> G(m*m,0),scale(m),wt(n);
  cerr<<"balancing "<<m<<" x "<<n<<endl;
  for(int j=0;j<n;j++){
   int a=ptr[j],b=ptr[j+1];
   double s=0;
   for(int l=a;l<b;l++)s+=entries[l].second*entries[l].second;
   // Avoid relying too much on columns with large entries.
   wt[j]=1./sqrt(max(1.,s));
   for(int k=a;k<b;k++){
    auto [i,t]=entries[k];
    auto r=G.data()+i*m;
    double z=wt[j]*t;
    for(int l=a;l<=k;l++)r[entries[l].first]+=z*entries[l].second;
   }
  }
  for(int i=0;i<m;i++){
   scale[i]=1./sqrt(max(1e-12,G[i*m+i]));
   for(int j=0;j<=i;j++)G[i*m+j]*=scale[i]*scale[j];
   G[i*m+i]+=1e-10;
  }
  for(int i=0;i<m;i++){
   auto x=G.data()+i*m;
   for(int j=0;j<=i;j++){
    auto y=G.data()+j*m;
    double z=x[j];
    for(int k=0;k<j;k++)z-=x[k]*y[k];
    if(j==i){if(!(z>0)){cerr<<"singular Gram "<<i<<" "<<z<<endl;return;}x[j]=sqrt(z);}
    else x[j]=z/y[j];
   }
  }
  vector<double> rhs(m),sol(n,0),tmp(m);
  for(int i=0;i<m;i++)rhs[i]=R[ids[i]].b;
  for(int round=0;round<4;round++){
   for(int i=0;i<m;i++){
     double z=scale[i]*rhs[i];
     for(int k=0;k<i;k++)z-=tmp[k]*G[i*m+k];
     tmp[i]=z/G[i*m+i];
   }
   for(int i=m-1;i>=0;i--){
     tmp[i]/=G[i*m+i];
     for(int k=0;k<i;k++)tmp[k]-=tmp[i]*G[i*m+k];
     tmp[i]*=scale[i];
   }
   for(int j=0;j<n;j++){
     double z=0;
     for(int k=ptr[j];k<ptr[j+1];k++)z+=entries[k].second*tmp[entries[k].first];
     sol[j]+=wt[j]*z;
   }
   double worst=0;
   for(int i=0;i<m;i++){
     long double z=R[ids[i]].b;
     for(auto e:R[ids[i]].v)z-=(long double)e.x*sol[pack[e.j]];
     rhs[i]=z;worst=max(worst,abs((double)z));
   }
   cerr<<"tail interpolation "<<round<<" peak residual "<<worst<<endl;
   if(worst<.000001)break;
  }
  bias.assign(N+1,0);
  cutpoint=order.size();
  ll maxadj=0,res=0;
  for(int j=0;j<n;j++){
   bias[cols[j]]=llround(sol[j]);
   maxadj=max(maxadj,abs(bias[cols[j]]));
  }
  for(int i:ids){
   auto&r=R[i];ll2 b=r.b;
   for(auto e:r.v)b-=(ll2)e.x*bias[e.j];
   r.b=safe(b);
   res=max(res,abs(r.b));
  }
  cerr<<"bias "<<maxadj<<" residual "<<res<<endl;
 }
};
struct Save:Balanced{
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
