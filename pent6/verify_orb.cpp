// Continuous exclusion of a pair of reflected cyclic trimers.
// C++17, standard library and signed __int128 integers.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>
#ifdef NDEBUG
#error Run with assertions enabled
#endif
using namespace std;
using Z=long long;
using U=uint64_t;
using W=__int128;
constexpr Z S=1000000000000LL,E=1000,D=16384;
constexpr int M=20;
struct Turn{Z c,s;};
Turn angle(int i,int m){
  while(i*2>m)i-=m;
  while(i*2< -m)i+=m;
  Z x=(Z)(W(2)*3141592653589793LL*i/(1000*m));
  Z term=S;
  Turn t{S,0};
  for(int j=1;j<=28;j++){
    term=(Z)(W(term)*x/(W(S)*j));
    assert(abs(term)<6*S);
    Z v=(j&2)?-term:term;
    if(j&1)t.s+=v;else t.c+=v;
  }
  return t;
}
struct Box{Z x,y,h;int k;};
struct Anchor{int i,a,b,d;};
struct Problem{
  int m,a,b,m5,depth;
  Turn R[2*M];
  U edges[2][M][3];
  vector<Anchor> anchors;
  Box B;
  Z C[M];
  int path[15];
  Z leaves=0,nodes=0;
  int maxdepth=0;
  Problem(int m,int a,int b,int depth):m(m),a(a),b(b),m5(m/5),depth(depth){
    assert(m%5==0&&m<=M&&m>=5&&0<a&&a<b&&b<m&&depth<=10);
    for(int i=0;i<2*m;i++)R[i]=angle(i%m,m);
    for(int f:{0,1})for(int j=0;j<m;j++){
      int h=(f?-1:1);
      int k=0;
      for(int u:{0,a,b}){
        U mask=0;
        for(int v:{0,a,b})mask|=U(1)<<((j+h*(v-u)+m)%m);
        edges[f][j][k++]=mask;
      }
    }
    for(int j=0;j<5;j++)anchors.push_back({j*m5,1,0,1});
    for(int i=0;i<=5;i++)anchors.push_back({2*m5,i,i,11});
    for(int i=0;i<=5;i++)anchors.push_back({0,i,0,6});
    for(int j=0;j<5;j++)for(int w:{1,2})anchors.push_back({j*m5,3-w,w,3});
    for(int j=0;j<5;j++)anchors.push_back({j*m5,1,1,2});
    for(int j=0;j<5;j++)for(int w:{1,3})anchors.push_back({j*m5,4-w,w,4});
    for(int j=0;j<5;j++)for(int w:{2,7})anchors.push_back({j*m5,9-w,w,9});
    for(int j=0;j<5;j++)for(int w:{1,2,3,4})anchors.push_back({j*m5,5-w,w,5});
  }
  bool pack(int f,U avail,U need){
    if(!need)return true;
    if(need&~avail)return false;
    int j=__builtin_ctzll(need);
    for(U mask:edges[f][j])
        if(!(mask&~avail)&&pack(f,avail^mask,need&~mask))return true;
    return false;
  }
  // 0 definitely outside, 1 undecided, 2 definitely inside.
  int slot(int f,int n,int j){
     int inside=2;
     for(int u=0;u<m;u+=m5){
        int v=(u+j)%m;
        Z x=R[u].c-R[v].c;
        Z y=R[v].s+(f?R[u].s:-R[u].s);
        for(int i=0;i<n;i++)
           y+=(i&1?2:-2)*R[v+m-path[i]].s;
        W c=W(C[v])*B.h + W(D)*(W(x)*B.x + W(y)*B.y);
        // The box is [(x-1)/h,(x+1)/h] x [(y-1)/h,(y+1)/h].
        W err=W(D)*(W(abs(x)+abs(y))+E*(W(4)*B.h+2*(abs(B.x)+1)+(2*n+2)*W(abs(B.y)+1)));
        if(c< -err)return 0;
        if(c<=err)inside=1;
     }
     return inside;
  }
  // Bit 0 iff parent slot can be off, bit 1 iff it can be on.
  int states(int f,int n,int parent,int steps){
    U may=U(1)<<parent,yes=0,link=0;
    for(int j=0;j<m;j++)if(j!=parent){
       int h=slot(f,n,j);
       if(h)may|=U(1)<<j;
       if(h==2)link|=U(1)<<j;
    }
    if(steps>0){
       for(U z=link;z;z&=z-1){
          int j=__builtin_ctzll(z);
          path[n]=j;
          int t=states(1-f,n+1,j,steps-1);
          if(!t)return 0;
          if(t==1)yes|=U(1)<<j;
          if(t==2)may^=U(1)<<j;
       }
    }
    U bit=U(1)<<parent;
    return int(pack(f,may^bit,yes))+2*int(pack(f,may,yes|bit));
  }
  bool witness(int i,int steps){
    auto A=anchors[i];
    for(int v=0;v<m;v++){
       Z s=A.a*R[(v+A.i)%m].c+A.b*R[(v+A.i+m5)%m].c;
       C[v]= (Z)(W(D-1)*s/A.d)-D*R[2*m5].c;
    }
    // Every anchor is strictly inside the pentagon by convexity.
    int p=states(0,0,0,steps);
    if(!p)return true;
    path[0]=0;
    int q=states(1,1,0,steps);
    return !(p&1&&q&2)&&!(p&2&&q&1);
  }
  bool exclusive(int f){
    if(m%3==0)return false;
    // Test q_f strictly inside, but its images under the opposite
    // centered rotations cannot supply any complete triple.
    U may=0;
    for(int j=0;j<m;j++){
      bool in=true;
      for(int u=0;u<m;u+=m5){
        Z x=R[u].c,y=(f?-1:1)*(R[u].s-2*R[(u+j)%m].s);
        W t=W(x)*B.x+W(y)*B.y-W(R[2*m5].c)*B.h;
        W err=W(abs(x)+abs(y))+W(E)*(B.h+abs(B.x)+3*abs(B.y)+4);
        if(j==0&&t<=err)return false;
        if(t< -err){in=false;break;}
      }
      if(in)may|=U(1)<<j;
    }
    return !pack(1-f,may,1);
  }
  bool contradiction(){
    int k=B.k;
    for(int i=0;i<5;i++)if(witness(i,0))return true;
    if(exclusive(0)||exclusive(1))return true;
    if(k<5)return false;
    for(int d=1;d<=depth&&k>=4+d;d++){
      int count=d<2?int(anchors.size()):d<3?27:d<5?32:17;
      for(int i=0;i<count;i++)if(witness(i,d))return true;
    }
    return false;
  }
  bool solve(Box r){
     B=r;nodes++;
     if(contradiction()){
       maxdepth=max(maxdepth,r.k);
       leaves++;
       return true;
     }
     if(r.k>=23||nodes>2000000){
       printf("unresolved %.11g %.11g width %.11g\n",double(r.x)/r.h,double(r.y)/r.h,2./r.h);return false;
     }
     for(int dx:{-1,1})for(int dy:{-1,1}){
       if(!solve({2*r.x+dx,2*r.y+dy,2*r.h,r.k+1}))return false;
     }
     return true;
  }
  bool run(){
     int L=1+m/2;
     for(int x=1-2*L;x<2*L;x+=2)for(int y=1-2*L;y<2*L;y+=2){
       if(!solve({x,y,2,1}))return false;
     }
     return true;
  }
};
int main(){
 Z nodes=0,leaves=0;
 int cases=0,analytical=0,kmax=0;
 for(int m:{10,15,20})for(int a=1;a<m;a++)for(int b=a+1;b<m;b++){
   if(gcd(m,gcd(a,b))!=1||b-a<a||m-b<b-a)continue;
   if(m==15&&a%3&&b%3&&a%3!=b%3){
      printf("Fourier m=%d a=%d b=%d\n",m,a,b);
      analytical++;
      continue;
   }
   Problem p(m,a,b,(m==20&&a==1&&b==2)?4:3);
   assert(p.run());
   printf("Verified m=%d a=%d b=%d nodes=%lld leaves=%lld max=%d\n",m,a,b,p.nodes,p.leaves,p.maxdepth);
   fflush(stdout);
   nodes+=p.nodes;leaves+=p.leaves;kmax=max(kmax,p.maxdepth);cases++;
 }
 printf("Cases %d + %d, nodes %lld, leaves %lld, max %d.\n",cases,analytical,nodes,leaves,kmax);
}
