#include <array>
#include <algorithm>
#include <complex>
#include <vector>
#include <cmath>
#include <cstdint>
#include <unordered_map>
#include <unordered_set>
#include <numeric>
#include <cstdio>
using namespace std;
using Pt=complex<double>;
struct Test{
 Pt U[2],V[2],L[2],H[2],q,root;int a,b,n;
 double c;
 vector<Pt> R;
 Test(int n_,int a_,int b_,double x,double y):q(x,y),a(a_),b(b_),n(n_){
    root=polar(1.,2*M_PI/n);c=cos(M_PI/n);
    for(int i=0;i<n;i++)R.push_back(pow(root,i));
    H[0]=R[a];H[1]=conj(H[0]);L[0]=R[b];L[1]=conj(L[0]);
    U[0]=(conj(H[0])-1.)*q;U[1]=conj(U[0]);
    V[0]=(conj(L[0])-1.)*q;V[1]=conj(V[0]);
 }
 bool ok(Pt z)const{
   for(auto r:R)if((z*r).real() < -c+1e-8)return false;
   return true;
 }
 int mask(Pt z)const{
   int m=0;
   for(int f:{0,1}){
      if(ok(H[f]*(z+U[f]))&&ok(L[f]*(z+V[f])))m|=1<<f;
      Pt p=conj(H[f])*z-U[f]; if(ok(p)&&ok(L[f]*(p+V[f])))m|=4<<f;
      Pt x=conj(L[f])*z-V[f];
      if(ok(x)&&ok(H[f]*(x+U[f])))m|=16<<f;
   }
   return m;
 }
 struct Vertex{
   Pt z;
   int j,from,step,m;
   array<int,12> ng;
 };
 struct Row{
   int ix,why[7],size;
   bool flag;
 };
 vector<Vertex> pts;
 unordered_map<uint64_t,int> ids;
 unordered_map<int,int> used;
 vector<Row> proof;
 int cap=80;
 int idx(Pt z,int j,int from,int step){
   uint64_t h=(j+1)*0x9e3779b185ebca87ULL;
   h+=uint64_t(llround(1e8*z.real()))*0x786abbac9a371f43ULL;
   h+=uint64_t(llround(1e8*z.imag()))*0x52e896d5efabab49ULL;
   auto [it,fresh]=ids.emplace(h,(int)pts.size());
   if(fresh){
      Vertex v{z,j,from,step,mask(z),{}};
      v.ng.fill(-1);
      pts.push_back(v);
   }
   return it->second;
 }
 int nb(int i,int step){
    if(pts[i].ng[step]>=0)return pts[i].ng[step];
    auto&v=pts[i];int f=step>>1&1;
    int a=step>>2,d=(a+1+(step&1))%3;
    int w[]={0,f?n-this->a:this->a,f?n-b:b};
    int j=(v.j+n+w[d]-w[a])%n;
    Pt x=a==0?v.z:a==1?conj(H[f])*v.z-U[f]:conj(L[f])*v.z-V[f];
    Pt z=d==0?x:d==1?H[f]*(x+U[f]):L[f]*(x+V[f]);
    int t=idx(z,j,i,step);
    pts[i].ng[step]=t;
    return t;
 }
 bool force(int i,int j){
    int v[]={i,nb(i,2*j),nb(i,2*j+1)};
    for(int l:v)used[l]=int(proof.size())-1;
    return true;
 }
 bool branch(int choice,unordered_set<int>&keep,int limit){
    used.clear();proof.clear();
    proof.push_back({0,{},0,false});
    vector<array<int,3>> queue;
    auto select=[&](int i,int j){
       int a=nb(i,2*j),b=nb(i,2*j+1);
       used[i]=used[a]=used[b]=(int)proof.size()-1;
       queue.push_back({i,a,b});
    };
    select(0,choice);
    for(int z=0;z<(int)queue.size();++z){
       if((int)queue.size()>limit)return false;
       auto tr=queue[z];
       for(int v:tr)for(int mask=pts[v].m;mask;mask&=mask-1){
          int j=__builtin_ctz(mask);
          for(int d:{0,1}){
             int i=nb(v,2*j+d);
             if(used.count(i))continue;
             Row row{i,{},0,false};
             int only=-1;
             for(int mm=pts[i].m;mm;mm&=mm-1){
                int k=__builtin_ctz(mm);
                auto it=used.find(nb(i,2*k));
                if(it==used.end())it=used.find(nb(i,2*k+1));
                if(it==used.end()){
                   if(only<0){only=k;continue;}
                   only=-2;break;
                }
                row.why[row.size++]=it->second;
             }
             if(only==-2)continue;
             proof.push_back(row);
             if(only>=0){select(i,only);continue;}
             proof.back().flag=true;
             for(int h=(int)proof.size()-1;h>=0;--h){
                if(!proof[h].flag)continue;
                auto&r=proof[h];
                keep.insert(r.ix);
                for(int w=0;w<r.size;++w)proof[r.why[w]].flag=true;
             }
             return true;
          }
       }
    }
    return false;
 }
 int run(Pt x,int j,int*out,int limit,int ntry){
    if(!ok(x))return 0;
    int m=mask(x);if(__builtin_popcount(m)>ntry)return 0;
    ids.clear();pts.clear();idx(x,j,-1,-1);
    unordered_set<int> keep{0};
    for(int mm=m;mm;mm&=mm-1)
       if(!branch(__builtin_ctz(mm),keep,limit))return 0;
    if((int)keep.size()>cap)return 0;
    int*p=out;
    vector<int> rec;
    for(int i:keep){
       rec.clear();for(int t=i;t;t=pts[t].from)rec.push_back(pts[t].step);
       if(p-out+rec.size()>7700)return 0;
       *p++=rec.size();for(auto it=rec.rbegin();it!=rec.rend();it++)*p++=*it;
    }
    return keep.size();
 }
 int grid(int n1,int n2,int*out,int limit,int ntry,int nsamp,int pick){
    int cnt=0;
    for(int d=n1;d<=n2;d++)for(int v=1;v<=d*4;v++)for(int u=0;u<=(abs(pick)==1?0:(n*d));u++){
       if(gcd(gcd(u,d),v)!=1)continue;
       Pt offset=(double(u)*((pick<0?conj(root):root)-1.)-double(v))*(imag(q)*2*imag(root)/d);
       for(int j=0;j<=n/2;j++){
          int*dst=out+cnt*8000;
          Pt x=R[j]*(1.-2e-7+offset);
          int k=run(x,j,dst+5,limit,ntry);
          if(k<=0)continue;
          dst[0]=d;dst[1]=u;dst[2]=j;dst[3]=k;dst[4]=v;
          if(++cnt>=nsamp)return cnt;
       }
    }
    return cnt;
 }
};
extern "C" int search_s(int n,int a,int b,double x,double y,int n1,int n2,int*out,int lim,int nt,int max,int verbose){
 Test s(n,a,b,x,y);
 return s.grid(n1,n2,out,lim,nt,max,verbose);
}
