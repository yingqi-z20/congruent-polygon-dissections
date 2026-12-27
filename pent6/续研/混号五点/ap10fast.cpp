// Two positive rotations and one negative rotation plus mirrors.
// Only integer interval arithmetic. Requires signed __int128 and C++17.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error Enable assertions.
#endif
using namespace std;


using I=int64_t;
using L=__int128_t;
constexpr I S=1LL<<38;
struct Range{
 I lo,hi;
 Range(I l=0,I h=0):lo(l),hi(h){assert(-4096*S<lo&&lo<=hi&&hi<4096*S);}
 Range operator+(Range b)const{return {lo+b.lo,hi+b.hi};}
 Range operator-(Range b)const{return {lo-b.hi,hi-b.lo};}
 Range operator-()const{return {-hi,-lo};}
 Range operator*(Range b)const{
   L a=L(lo)*b.lo,c=L(hi)*b.lo,d=L(lo)*b.hi,e=L(hi)*b.hi;
   L m=min(min(a,c),min(d,e)),M=max(max(a,c),max(d,e));
   return {I(m<0?(m-(S-1))/S:m/S),I(M>0?(M+(S-1))/S:M/S)};
 }
 I len()const{return hi-lo;}
};
Range one(S,S);
Range nth(int i,int j){return {(S*i-(j-1))/j,(S*i+j-1)/j};}
struct Point{
 Range x,y;
 Point operator+(Point b)const{return {x+b.x,y+b.y};}
 Point operator-(Point b)const{return {x-b.x,y-b.y};}
 Point operator*(Point b)const{return {x*b.x-y*b.y,x*b.y+y*b.x};}
 Point bar()const{return {x,-y};}
 Point scale(Range t)const{return {x*t,y*t};}
};
Point v[5];Range H;
void constants(){
 // Integer enclosures verified by inequalities below.
 auto val=[](I u){return Range(u,u+1);};
 Range c=val(84941944623),s=val(261424424584),h=val(222380898095),f=val(161569179882);
 assert(c.lo>0&&s.lo>0&&h.lo>0&&f.lo>0);
 auto pp=[](I p){return 4*L(p)*p+2*L(S)*p-L(S)*S;};
 auto qq=[](I p){return 4*L(p)*p-2*L(S)*p-L(S)*S;};
 assert(pp(c.lo)<0&&pp(c.hi)>0&&qq(h.lo)<0&&qq(h.hi)>0);
 auto check=[](Range a,Range b){return L(a.lo)*a.lo+L(b.hi)*b.hi<L(S)*S&&L(a.hi)*a.hi+L(b.lo)*b.lo>L(S)*S;};

 if(!check(s,c))s={s.lo-10,s.hi+10};
 if(!check(f,h))f={f.lo-10,f.hi+10};
 assert(check(s,c)&&check(f,h));
 H=h;v[0]={one,{}};v[1]={c,s};v[2]={-h,f};v[3]=v[2].bar();v[4]=v[1].bar();
}
struct Z{
 Range x[5];
 Z plus(const Z &b)const{
    Z z;for(int i=0;i<5;i++)z.x[i]=x[i]+b.x[i];return z;
 }
 Z minus(const Z &b)const{
    Z z;for(int i=0;i<5;i++)z.x[i]=x[i]-b.x[i];return z;
 }
 Z bar()const{
    Z z;for(int i=0;i<5;i++)z.x[i]=x[(5-i)%5];return z;
 }
 Z rot(int k,bool neg)const{
    Z z;for(int i=0;i<5;i++){auto t=x[(i+k)%5];z.x[i]=neg?-t:t;}return z;
 }
 Z scale(Range t)const{
    Z z;for(int i=0;i<5;i++)z.x[i]=x[i]*t;return z;
 }
};
Z vertex[5];
Z project(Point z){
 Z p;
 for(int k=0;k<5;k++)p.x[k]=v[k].x*z.x-v[k].y*z.y;
 return p;
}
inline int classify(const Z&z){
 int in=1;
 for(auto t:z.x){if(t.hi< -H.hi)return -1;in&=t.lo> -H.lo;}return in;
}
struct Bits{
 uint64_t z[3]={};
 void set(int n){z[n/64]|=1ULL<<(n%64);}
 Bits operator&(Bits t)const{return {z[0]&t.z[0],z[1]&t.z[1],z[2]&t.z[2]};}
 Bits operator|(Bits t)const{return {z[0]|t.z[0],z[1]|t.z[1],z[2]|t.z[2]};}
 explicit operator bool()const{return z[0]||z[1]||z[2];}
};
int s=1,b=1,num;
Bits full,local[10][16],swaplink[10][16];
void prepare(){
 full={};num=0;
 for(auto &u:local)for(auto &v:u)v={};
 for(int alpha=0;alpha<32;alpha++){
    int beta=0;bool good=true;
    for(int j=0;j<5;j++){
       int k=((alpha>>((j+s)%5))&1)+((alpha>>((j+5-s)%5))&1);
       if(k>1)good=false;
       if(k==0)beta|=1<<j;
    }
    if(!good)continue;
    for(int x=0;x<32;x++)if(!(x&~alpha))for(int y=0;y<32;y++)if(!(y&~beta)){
       int n=num++;full.set(n);
       for(int j=0;j<5;j++)for(int f=0;f<2;f++){
          int e=j+5*f,k=(j+(f?5-b:b))%5;
          int out=((alpha>>j)&1)&&(((x>>j)&1)==f);
          int in=((beta>>k)&1)&&(((y>>k)&1)==f);
          local[e][1<<(out+2*in)].set(n);
       }
    }
 }
 assert(num==152);
 for(int e=0;e<10;e++)for(int i=0;i<16;i++){
    Bits w={},z={};
    for(int j=0;j<4;j++)if(i>>j&1){
       w=w|local[e][1<<j];z=z|local[e][1<<((j/2)+2*(j%2))];
    }
    local[e][i]=w;swaplink[e][i]=z;
 }
}
long long visited=0;int budget=7,limit=44;
struct Solver{
 Z T[10];
 Solver(Range x,Range y){
   Z t=project({x,y});for(int j=0;j<5;j++)for(int f=0;f<2;f++)T[j+5*f]=(f?t.bar():t).rot(5-j,true);
 }
 int test(Z p,int par,int depth,bool unknown=false){
    visited++;
    Bits w=full;int todo=0,unk=0;
    for(int i=0;i<10;i++)if(i!=par){
       int loc=classify(T[i].minus(p));
       if(loc<0){
          w=w&local[i][1];if(!w)return unknown;
       }else{
          todo|=1<<i;
          if(loc==0)unk|=1<<i;
       }
    }
    if(depth>1){
       for(int i=0;i<10;i++)if(todo>>i&1){
          int m=test(T[i].minus(p),i,depth-1,(unk>>i)&1);
          w=w&swaplink[i][m];if(!w)return unknown;
       }
    }
    if(par<0)return 1;
    int m=unknown;
    for(int i=0;i<4;i++)if(w&local[par][1<<i])m|=1<<i;
    return m;
 }
 bool check(int depth){
   static Z hit[6];static int hs[6]={};
   if(classify(T[0])<0)return true;
   auto remember=[&](Z p,int k,int j){
      if(j==0)return;
      for(int i=j;i>=1;i--){hit[i]=hit[i-1];hs[i]=hs[i-1];}
      hit[0]=p;hs[0]=k;
   };
   for(int j=0;j<6&&hs[j];j++){
      if(hs[j]>(depth<12?3:depth<18?4:depth<21?5:budget))continue;
      if(!test(hit[j],-1,hs[j])){remember(hit[j],hs[j],j);return true;}
   }
   auto win=[&](Z p,int k){
       if(test(p,-1,k))return false;
       remember(p,k,5);return true;
   };
   auto radial=[&](int a,int m,int k,int modes){
      Z p=vertex[0].scale(nth(a,m));
      if(win(p,k))return true;
      if(2*a<=m){
         if((modes&1)&&win(p.plus(vertex[1].scale(nth(a,m))),k))return true;
         if((modes&2)&&win(p.plus(vertex[1].scale(nth(m-a,m))),k))return true;
      }
      return false;
   };
   int hi=depth<8?1:depth<13?2:depth<15?3:depth<17?4:depth<21?5:depth<27?6:budget;
   for(int k=1;k<=hi;k++){
      if(win(vertex[0],k)||win(Z{},k))return true;
      if(k>=7)continue;
      if(k>4)for(int a:{1,2,3,7,30,28,14,24,16})if(radial(a,32,k,1))return true;
      int M=k<=2?16:k==3?16:k==4?32:k==5?16:8;
      for(int m=2;m<=M;m*=2){
         for(int a=1;a<m;a+=2)if(radial(a,m,k,3))return true;
      }
   }
   if(depth>=21){
      for(int k=2;k<=min(hi,depth<25?4:depth<31?5:6);k++)for(int m=k<=3?32:k==4?64:k==5?32:16;m<=64;m*=2){
           for(int j=1;j<m;j+=2)if(radial(j,m,k,3))return true;
      }
   }
   if(depth>=23){
      for(int k=3;k<=min(hi,depth<26?3:depth<31?4:5);k++)for(int j=1;j<=16;j++)for(int a=j+1;a+j<32;a++){
         Z p=vertex[0].scale(nth(j,32)).plus(vertex[1].scale(nth(a,32)));
         if(win(p,k))return true;
      }
   }
   return false;
 }
};
long long nodes=0;
int hardest=0;
bool walk(Range x,Range y,int depth){
  hardest=max(hardest,depth);nodes++;
  if(!(nodes%1000))cerr<<s<<","<<b<<" step "<<nodes<<" "<<hardest<<" x="<<double(x.lo)/S<<" y="<<double(y.lo)/S<<endl;
  Solver q(x,y);
  if(q.check(depth))return true;
  if(depth>=limit){
     cout<<"miss "<<s<<" "<<b<<" x "<<double(x.lo)/S<<" "<<double(x.hi)/S<<" y "<<double(y.lo)/S<<" "<<double(y.hi)/S<<endl;
     return false;
  }
  if(x.len()>=y.len()){
     I m=(x.lo+x.hi)/2;
     return walk({x.lo,m},y,depth+1)&&walk({m,x.hi},y,depth+1);
  }
  I m=(y.lo+y.hi)/2;
  return walk(x,{y.lo,m},depth+1)&&walk(x,{m,y.hi},depth+1);
}
int main(int argc,char**argv){
 constants();for(int i=0;i<5;i++)for(int j=0;j<5;j++)vertex[i].x[j]=v[(i+j)%5].x;
 if(argc>3)budget=atoi(argv[3]);if(argc>4)limit=atoi(argv[4]);
 for(s=1;s<=2;s++)for(b=0;b<=2;b++){
    if(argc>1&&s!=atoi(argv[1]))continue;
    if(argc>2&&b!=atoi(argv[2]))continue;
    prepare();nodes=visited=hardest=0;
    bool ok;
    if(argc>6){I x=atof(argv[5])*S,y=atof(argv[6])*S,h=S>>18;
        ok=walk({x-h,x+h},{y-h,y+h},38);
    }else ok=walk({-S,S},{-S,S},0);
    cout<<s<<" "<<b<<" "<<ok<<" nodes "<<nodes<<" visits "<<visited<<" depth "<<hardest<<endl;
 }
}
