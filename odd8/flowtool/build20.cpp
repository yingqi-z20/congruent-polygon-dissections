#include "endpoints.hpp"
// Candidate generation. The eventual checker reconstructs every cell exactly.
#include <iostream>
#include <iomanip>
#include <complex>
#include <vector>
#include <unordered_map>
#include <unordered_set>
#include <array>
#include <fstream>
#include <random>
#include <algorithm>
#include <cassert>
using namespace std;
using C=complex<double>;
using V=vector<double>;
using ull=uint64_t;
using Rows=array<int,8>;
const double pi=acos(-1.),eps=1e-9;
const C U=polar(1.,pi/10),M=(1.+U)*.5;
struct Poly{
 int n=0;
 array<C,32> z;
 Poly()=default;
 Poly(initializer_list<C> q){for(auto x:q)z[n++]=x;}
 void push(C a){assert(n<32);z[n++]=a;}
 C center()const{C p=0;for(int i=0;i<n;i++)p+=z[i];return p/double(n);}
};
V uniq(V v){
 sort(v.begin(),v.end());
 v.erase(unique(v.begin(),v.end(),[](double a,double b){return b-a<eps;}),v.end());
 return v;
}
struct Data{
 C z[20],v[40];double b,a,d,r,r0,b0,a0;int shift,cs;V h[5],y,w;
 vector<C> ns;
 array<ull,12> prime;
 unordered_map<ull,int> map[5];
 vector<Rows> var;
 vector<ull> tags;
 unordered_set<ull> seen;
 int Mrow=0,N=0,nx=0,ny=0;
 mt19937_64 gen;
 ofstream out;
 Data(string base,bool endpoints):gen(18002025){
   ifstream in(base+".txt");
   C t;
   in>>r>>b>>a>>d>>r0>>b0>>a0>>shift>>t;
   assert(in&&r==0&&b>r&&a>b&&d>a);
   int c;double h0;while(in>>c>>h0)if(abs(h0)<a+eps)h[c].push_back(h0);
   for(auto&s:h)s=uniq(s);
   for(int i=0;i<20;i++){
      z[i]=polar(1.,pi*i/10.);
      v[i]=t*z[i];v[i+20]=conj(t)*z[i];
      for(double x:h[i%5])if(abs(x+real(v[i]/M))<d+eps)y.push_back(x+real(v[i]/M));
      w.push_back(real(v[i]));
   }
   for(double l:{r,b,a,d,r0,b0,a0}){y.push_back(l);y.push_back(-l);}
   y=uniq(y);w=uniq(w);
   for(int i=0;i<10;i++)ns.push_back(z[i]/M),prime[i]=gen();
   for(int i=0;i<10;i++)ns.push_back(z[i]);
   cerr<<"init b,a,d,z "<<b<<" "<<a<<" "<<d<<" "<<shift<<" lengths "<<h[0].size()<<" "<<h[1].size()<<" "<<y.size()<<" "<<w.size()<<endl;
   if(endpoints)return;
   out.open(base+".raw",ios::binary);
   int q[2]={};out.write((char*)q,8);
   tags.push_back(0);
 }
 inline ull key(C p,int layer){
   ull k=0;
   for(int j=0;j<10;j++){
      auto& v=h[(layer+j)%5];auto u=lower_bound(v.begin(),v.end(),real(p*ns[j]))-v.begin();
      k+=prime[j]*u;
   }
   return k;
 }
 void row(const int*r,int k){
   if(!k)throw runtime_error("degree zero");
   for(int j=0;j<k;j++){
      int e[3]={Mrow,r[j],1};out.write((char*)e,12);
   }
   ++Mrow;
 }
 int side(C z){
   double p=0,q=0;
   for(int i=0;i<10;i++){
     double h=abs(real(z*ns[i]));
     if(h>p){q=p;p=h;}
     else if(h>q)q=h;
   }

   if(p<b&&q<b0)return 1;
   if(p<a&&q<a0)return 0;
   if(p<d)return 1;
   return 2;
 }

 #include "flag20.example"
 void source(const Poly&poly){
   C x=poly.center();
   if(side(x)!=0)return;
   Rows w{};
   int ids[8],k=0;
   for(int t=0;t<8;t++){
      int i=t>=4?20+(cs+shift+(t-4)*5)%20:cs+t*5;
      C p=x+v[i];
      if(side(p)==1){
         w[t]=++N;tags.push_back(gen());
         ids[k++]=w[t];
      }
   }
   if(fl){emit(poly,w);nx++;return;}
   row(ids,k);
   auto ok=map[cs].emplace(key(x,cs),nx).second;assert(ok);
   var.push_back(w);
   nx++;
 }
 void target(C p){
   if(side(p)!=1)return;
   ++ny;
   int ids[20],k=0;ull sig=0;
   for(int i=0;i<20;i++){
      C q=p-v[i];
      double f=norm(q);if(f>a*a+eps||f<b0*b0*norm(M)-eps)continue;
      int j=(20+lround(arg(q)*10/pi))%20;
      C x=q*conj(z[j]);
      bool rev=x.imag()<0;
      if(rev)x=conj(x);
      double s=real(x/M),h=real(x*U/M);
      if((s>=b||h>=b0)&&s<a&&h<a0){
         int l=(i+20-j)%20;
         int c=rev?(40-shift-l)%5:l%5;
         int col=rev?4+((40-l-c-shift)%20)/5:l/5;
         auto it=map[c].find(key(x,c));if(it==map[c].end()){cerr<<x<<" absent "<<c<<" "<<p<<" "<<i<<"\n";abort();}
         int u=var[it->second][col];
         if(!u){cerr<<"bad "<<x<<" "<<l<<" "<<p<<endl;abort();}
         ids[k++]=u;sig+=tags[u];
      }
   }
   if(seen.insert(sig).second)row(ids,k);
 }
 template<bool src>void visit(Poly p,int dir=0){
   if(dir==(src?10:20)){
      if(src)source(p);else target(p.center());
      return;
   }
   C normal=ns[dir];const V& levels=src?h[(cs+dir)%5]:dir>=10?w:y;
   double lo=1e8,hi=-1e8;
   for(int j=0;j<p.n;j++){
      double x=real(p.z[j]*normal);
      lo=min(lo,x);hi=max(hi,x);
   }
   auto it=upper_bound(levels.begin(),levels.end(),lo+eps);
   while(it!=levels.end()&&*it<hi-eps){
     Poly left,right;
     C x=p.z[p.n-1];double dx=real(x*normal)-*it;
     for(int j=0;j<p.n;j++){
        C y=p.z[j];double dy=real(y*normal)-*it;
        if(abs(dx)>eps&&abs(dy)>eps&&((dx>0)!=(dy>0))){
           C u=x+(y-x)*(dx/(dx-dy));left.push(u);right.push(u);
        }
        if(dy<=eps)left.push(y);
        if(dy>=-eps)right.push(y);
        x=y;dx=dy;
     }
     assert(left.n>=3&&right.n>=3);
     visit<src>(left,dir+1);
     p=right;++it;
   }
   visit<src>(p,dir+1);
 }
 void run(string base){
   for(cs=0;cs<5;cs++){

   visit<true>({b0,a,a*M,b0*M});
   cerr<<"layer "<<cs<<" nx "<<nx<<" N "<<N<<endl;}
   ofstream f(base+".var",ios::binary);
   for(int c=0;c<5;++c) {
       int k=map[c].size();f.write((char*)&k,4);
   }
   f.write((char*)var.data(),sizeof(Rows)*nx);f.close();
   cerr<<"X "<<nx<<" vars "<<N<<endl;
   visit<false>({0.,b,b*U});
   visit<false>({a0,d,d*U,a0*U});
   cerr<<"Y "<<ny<<" rows "<<Mrow-nx<<" total "<<Mrow<<endl;
   out.seekp(0);int q[2]={Mrow,N};out.write((char*)q,8);
 }
};
int main(int argc,char**argv){
 if(argc<2||argc>3)return 2;
 Data f(argv[1],argc==3);
 if(argc==3)f.emit_all(argv[1],argv[2]);else f.run(argv[1]);
}
