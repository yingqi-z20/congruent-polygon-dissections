#include <random>
#include <map>
#include <unordered_map>
#include <chrono>
#include "park.hpp"

struct Rescue:Thin{
 struct Hidden{int j;ll x;int epoch;};
 vector<vector<Entry>> bycol,parents,children;
 vector<vector<Hidden>> hidden;
 vector<int> from,pos;
 int epoch=0,ev0=0,op0=0;
 vector<ll> divs;vector<double> z,v;
 vector<char> seen,used;
 vector<int> touch,cols;
 vector<int> bad;
 vector<int> rescued;
 void init(){
   bycol.resize(N+1);parents.resize(M);children.resize(M);hidden.resize(M);
   from.resize(N+1);pos.resize(M,-1);
   divs.resize(M,1);z.resize(M);seen.resize(M);v.resize(N+1);used.resize(N+1);rescued.resize(N+1);
 }
 void sync(){
   for(;ev0<(int)ops.size();ev0++){
     auto e=ops[ev0];
     children[e.i].push_back({e.k,e.u});
     parents[e.k].push_back({e.i,e.u});
   }
   for(;op0<(int)order.size();op0++)pos[order[op0]]=op0;
 }
 void park(int target,int floor,int exp){
   epoch++;
   thin(target,floor,exp);
   for(int i=0;i<M;i++){
     for(auto e:held[i]){
       if(!from[e.j])from[e.j]=epoch;
       assert(from[e.j]==epoch);
       bycol[e.j].push_back({i,e.x});
       hidden[i].push_back({e.j,e.x,epoch});
     }
     vector<Entry>().swap(held[i]);
   }
 }
 void resetz(){for(int i:touch){z[i]=0;seen[i]=0;}touch.clear();}
 void resetv(){for(int j:cols){v[j]=0;used[j]=0;}cols.clear();}
 void walk(bool fwd){
   priority_queue<pair<int,int>> a;
   auto add=[&](int i,double w){
     if(!seen[i]){
       seen[i]=1;touch.push_back(i);
       int p=pos[i]<0?M:pos[i];a.push({fwd?-p:p,i});
     }
     z[i]+=w;
   };
   for(int i:touch){
     int p=pos[i]<0?M:pos[i];a.push({fwd?-p:p,i});
   }
   while(!a.empty()){
     int i=a.top().second;a.pop();
     if(!z[i])continue;
     z[i]/=divs[i];
     if(fwd&&abs(z[i]-round(z[i]))>1e-6)throw runtime_error("nonint");
     if(fwd)z[i]=round(z[i]);
     for(auto e:(fwd?children[i]:parents[i]))add(e.j,-e.x*z[i]);
   }
 }
 int select(int r){
   z[r]=seen[r]=1;touch.push_back(r);walk(false);
   for(int i:touch)if(z[i]){
     for(auto e:hidden[i])if(from[e.j]==e.epoch){
       if(!used[e.j])used[e.j]=1,cols.push_back(e.j);
       v[e.j]+=e.x*z[i];
     }
   }
   int j=0,best=INT32_MAX;ll a=MAXABS,g=0;
   for(int k:cols)if(v[k]){
     if(abs(v[k]-round(v[k]))>1e-6)throw runtime_error("nonintv");
     v[k]=round(v[k]);if(!v[k])continue;
     g=gcd(g,abs(llround(v[k])));
     int score=int(bycol[k].size())+rescued[k]*10;
     if(abs(v[k])<a||(abs(v[k])==a&&score<best)){
       j=k;a=abs(v[k]);best=score;
     }
   }
   if(!j||a!=g||!a||R[r].b%a){
     cerr<<"fail bad "<<r<<" b="<<R[r].b<<" choice "<<j<<" a="<<a<<" g="<<g<<" touch "<<touch.size()<<" cols "<<cols.size()<<endl;
   }
   if(a!=g||!j||!a||R[r].b%a)throw runtime_error("no divisor");resetv();resetz();return j;
 }
 void inject(int j){
   assert(from[j]);
   for(auto e:bycol[j]){assert(!seen[e.j]);seen[e.j]=1;z[e.j]=e.x;touch.push_back(e.j);}
   walk(true);from[j]=0;bycol[j].clear();rescued[j]++;
   for(int i:touch)if(z[i]){
     auto&r=R[i];
     auto it=lower_bound(r.v.begin(),r.v.end(),j,[](Entry e,int j){return e.j<j;});
     assert(it==r.v.end()||it->j!=j);
     r.v.insert(it,{j,llround(z[i])});
     if(!r.pivot){r.pivot=-1;nr0--;}
     if(r.pivot<0){C[j].push_back(i);nz++;}
   }
   resetz();
 }
 int total=0;
 void rescue(){
   sync();
   bad.clear();
   for(int i=0;i<M;i++)if(!R[i].pivot&&R[i].b)bad.push_back(i);
   int m=bad.size(),k=0,sz=0;ll maxb=0;
   while(!bad.empty()){
     if(getenv("BEST")){
       int a=int(bad.size())-1;
       for(int t=0;t<a;t++)if(parents[bad[t]].size()<parents[bad[a]].size())swap(bad[t],bad[a]);
     }
     int i=bad.back();bad.pop_back();
     auto&r=R[i];if(r.pivot||!r.b)continue;
     int j=select(i);
     if(!j)throw runtime_error("no witness");
     inject(j);k++;
     assert(r.v.size()==1&&r.v[0].j==j);
     if(abs(r.v[0].x)!=1){
       ll d=abs(r.v[0].x);assert(!(r.b%d));r.v[0].x/=d;r.b/=d;divs[i]=d;
     }
     int e0=ops.size();
     pivot(i,j);sync();sz=max(sz,int(ops.size())-e0);
     for(int e=e0;e<ops.size();e++){
       int l=ops[e].k;
       if(!R[l].pivot&&R[l].b)bad.push_back(l);
     }
     maxb=max(maxb,abs(r.b));
     if(k%1000==0)cerr<<"rescued "<<k<<" pending "<<bad.size()<<" maxb "<<maxb<<" max degree "<<sz<<endl;
   }
   total+=k;
   cerr<<"rescue "<<m<<" -> "<<k<<" total "<<total<<" peak "<<maxb<<" degree "<<sz<<" pivots "<<order.size()<<" ops "<<ops.size()<<endl;
 }
 int stats(){
   int m=0,n=0;ll maxa=0,maxb=0;
   for(auto&r:R)if(r.pivot<0){m++;maxb=max(maxb,abs(r.b));for(auto e:r.v)maxa=max(maxa,abs(e.x));}
   for(auto&c:C)if(c.size())n++;
   cerr<<"tail "<<m<<" x "<<n<<" maxa "<<maxa<<" maxb "<<maxb<<" nz "<<nz<<endl;return m;
 }
 void back(string dest){
   vector<ll> dx(N+1,0);ll adj=0;
   for(int k=order.size()-1;k>=0;k--){
     auto&r=R[order[k]];ll2 b=r.b;ll a=0;
     for(auto e:r.v){b-=(ll2)e.x*dx[e.j];if(e.j==r.pivot)a=e.x;}
     assert(abs(a)==1);dx[r.pivot]=safe(a*b);adj=max(adj,abs(dx[r.pivot]));
   }
   cerr<<"adjustment "<<adj<<" / "<<B<<endl;
   ofstream out(dest);out<<B<<"\n";
   for(int k=1;k<=N;k++)out<<X[k]+dx[k]<<"\n";
 }
};
