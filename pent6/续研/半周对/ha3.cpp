#include <complex>
#include <algorithm>
#include <array>
#include <vector>
#include <iostream>
#include <cmath>
#include <cstdint>
#include <map>
#include <set>
#include <string>
#include <cassert>
#ifdef NDEBUG
#error Enable assertions.
#endif
using namespace std;
int model=0,chart=0;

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
   return {I((m-(S-1))/S),I((M+(S-1))/S)};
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
int classify(Point z){
 // Combine each conjugate pair of supporting lines using |y|.
 if(z.x.hi< -H.hi||z.x.lo>S||z.y.lo>v[1].y.hi||z.y.hi< -v[1].y.hi)return -1;
 Range t(max(I(0),max(z.y.lo,-z.y.hi)),max(z.y.hi,-z.y.lo));
 Range c=v[1].x,s=v[1].y,f=v[2].y;
 if(L(z.x.hi)*(z.x.hi>=0?c.hi:c.lo)+L(H.hi)*S<L(s.lo)*t.lo)return -1;
 if(L(H.hi)*(S-z.x.lo)<L(f.lo)*t.lo)return -1;
 if(z.x.lo<= -H.lo)return 0;
 if(L(z.x.lo)*(z.x.lo>=0?c.lo:c.hi)+L(H.lo)*S<=L(s.hi)*t.hi)return 0;
 if(L(H.lo)*(S-z.x.hi)<=L(f.hi)*t.hi)return 0;
 return 1;
}
struct Box{
 Range d,x,y,u,w;
 Point root()const{
   if(chart==1)return Point{H,v[2].y};
   if(chart==2)return v[1];
   auto c=[](I n,int up){L a=L(S)*S-L(n)*n,b=L(S)*S+L(n)*n;return I((a*S+(up?b-1:0))/b);};
   auto s=[](I n,int up){L a=2*L(S)*n,b=L(S)*S+L(n)*n;return I((a*S+(up?b-1:0))/b);};
   return {{c(u.hi,0),c(u.lo,1)},{s(u.lo,0),s(u.hi,1)}};
 }
};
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
struct Orbit{
    Z D[2],Q[2],D2[2],Q2[2];
    int k[2];bool neg;
    Orbit(Point d,Point q){
        D[0]=project(d);D[1]=D[0].bar();
        Q[0]=project(q);Q[1]=Q[0].bar();
        for(int f:{0,1}){D2[f]=D[f].plus(D[f]);Q2[f]=Q[f].plus(Q[f]);}
        assert(chart==1||chart==2);k[0]=(chart==1?3:1);k[1]=5-k[0];neg=chart==1;
    }
    struct Link{
        Z other; // J x or Jq y
        Z left,right; // +/- images or preimages
    };
    Link link(const Z& x,int i)const{
        int f=i&1;
        if(i<2){
           Z w=x.minus(D[f]).rot(k[f],neg);
           return {D2[f].minus(x),Q[f].plus(w),Q[f].minus(w)};
        }else{
           Z w=x.minus(Q[f]).rot(k[1-f],neg);
           return {Q2[f].minus(x),D[f].plus(w),D[f].minus(w)};
        }
    }
    int mask(const Z& x)const{
        int ans=0;
        for(int f:{0,1}){
           if(classify(D2[f].minus(x))>=0){
               Z w=x.minus(D[f]).rot(k[f],neg);
               if(classify(Q[f].plus(w))>=0||classify(Q[f].minus(w))>=0)ans|=1<<f;
           }
           Z u=x.minus(Q[f]).rot(k[1-f],neg);
           if(classify(D[f].plus(u))>=0&&classify(D[f].minus(u))>=0)ans|=4<<f;
        }
        return ans;
    }
    bool failed(const Z& x,int ban,int &fuel){
        if(fuel<=0||classify(x)!=1)return false;
        int m=mask(x)&~(1<<ban);
        if(!m)return true;
        if((m&(m-1)))return false;
        return active(x,__builtin_ctz(m),fuel);
    }
    bool dead(const Z& x,int i,int &fuel){
        // x is occupied via arc i. All other incident arcs cannot use x.
        if(--fuel<=0)return false;
        for(int j=0;j<4;j++)if(j!=i){
          Link e=link(x,j);
          int f=j%2;
          if(j<2){
             if(classify(e.other)<0)continue;
             if(failed(e.other,f,fuel)||failed(e.left,2+f,fuel)||failed(e.right,2+f,fuel))return true;
          }else{
             int a=classify(e.left),b=classify(e.right);
             if(a<0||b<0)continue;
             if(classify(e.other)<0){
               if(failed(e.left,f,fuel)||failed(e.right,f,fuel))return true;
             }else if((a>0&&!(mask(e.left)&~(1<<f)))||(b>0&&!(mask(e.right)&~(1<<f)))){
               if(dead(e.left,f,fuel)||dead(e.right,f,fuel)||dead(e.other,j,fuel))return true;
             }
          }
          if(fuel<=0)return false;
        }
        return false;
    }
    bool active(const Z& x,int i,int&fuel){
        // Check all orientations of the requested role.
        Link e=link(x,i);int f=i&1;
        if(i>=2){
           if(classify(e.left)<0||classify(e.right)<0)return true;
           return dead(e.left,f,fuel)||dead(e.right,f,fuel)||failed(e.other,i,fuel)||dead(x,i,fuel);
        }
        if(classify(e.other)<0)return true;
        if(dead(e.other,i,fuel)||dead(x,i,fuel))return true;
        if(classify(e.left)>=0&&!dead(e.left,2+f,fuel)&&!failed(e.right,2+f,fuel))return false;
        return classify(e.right)<0||dead(e.right,2+f,fuel)||failed(e.left,2+f,fuel);
    }
    bool bad(const Z& x,int cap=3,int fuel=12){
       int m=mask(x);
       if(__builtin_popcount(m)>cap)return false;
       for(int t=m;t;t&=t-1){
          int steps=fuel;
          if(!active(x,__builtin_ctz(t),steps))return false;
       }
       return true;
    }
};
struct Solver{
 Point d,q,r,g;
 Solver(Box b):d({b.d,b.w}),q({b.x,b.y}),r(b.root()),g(model==1?Point{-r.y,-r.x}:r.bar()){}
 // Test all partners using expanded affine formulas.
 int candidates(Point z){
    int ok=0;
    auto near=[&](Point p){
       auto sq=[](Range a){I x=max(I(0),max(a.lo,-a.hi));return L(x)*x;};
       return sq(p.x)+sq(p.y)<=L(v[1].y.hi)*v[1].y.hi;
    };
    for(int f=0;f<2;f++){
       Point D=f?d.bar():d,Q=f?q.bar():q,R=f?g:r;
       Point a=z-D,b=z-Q;
       if(near(a)&&classify(D-a)>=0){
          Point c=R*a;
          if(classify(Q+c)>=0)ok|=1<<f;
          if(classify(Q-c)>=0)ok|=4<<f;
       }
       if(near(b)){
          Point c=R.bar()*b;
          if(classify(D+c)>=0&&classify(D-c)>=0)ok|=16<<f;
       }
    }
    return ok;
 }
 bool segment(Point A,Point B,int mask=63){
    struct Q{
       I a,b;
       bool operator<(Q e)const{return L(a)*e.b<L(b)*e.a;}
    };
    pair<Q,Q> piece[6];int n=0;
    Q start={0,1},end={1,1};
    if(mask!=63){
       for(auto a:v){
          I p=(a.x*A.x+a.y*A.y+H).lo;
          I r=(a.x*B.x+a.y*B.y+H).lo;
          if(p<=0&&r<=0)return true;
          if(p<=0)start=max(start,Q{-p,r-p});
          if(r<=0)end=min(end,Q{p,p-r});
          if(!(start<end))return true;
       }
    }
    for(int k=0;k<6;k++){
       if(!(mask>>k&1))continue; int f=k%2;
       auto partners=[&](Point x)->array<Point,2>{
          Point D=f?d.bar():d,Q=f?q.bar():q,R=f?g:r;
          if(k>=4){
             Point y=R.bar()*(x-Q);
             return {D+y,D-y};
          }
          Point y=x-D,t=R*y;
          return {D-y,k<2?Q+t:Q-t};
       };
       auto P=partners(A),R=partners(B);
       Q l={0,1},u={1,1};
       for(int z=0;z<2;z++){
          for(auto a:v){
             I p=(a.x*P[z].x+a.y*P[z].y+H).hi;
             I r=(a.x*R[z].x+a.y*R[z].y+H).hi;
             if(p<0&&r<0){u={-1,1};break;}
             if(p<0)l=max(l,Q{-p,r-p});
             if(r<0)u=min(u,Q{p,p-r});
          }
          if(u<l)break;
       }
       if(!(u<l)){
           if(!(start<l)&&!(u<end))return true;
           piece[n++]={l,u};
       }
    }
    sort(piece,piece+n,[](const auto&a,const auto&b){return a.first<b.first;});
    Q reach=start;
    for(int i=0;i<n;i++){auto [l,u]=piece[i];
       if(reach<l)return false;
       reach=max(reach,u);
    }
    return !(reach<end);
 }
 bool axes(int gran){
    Point left={-one,d.y+d.y},right={one,left.y};
    if(!segment(left,right,58))return false;
    if(gran<2)return true;
    Point a=r*Point{{},d.y};
    for(Point b:{q-a,q+a}){
       if(!segment(b-r,b+r,47))return false;
    }
    if(gran<4)return true;
    a=r.bar()*Point{{},q.y};
    if(!segment(d-a-r.bar(),d-a+r.bar(),62))return false;
    if(!segment(d+a-r.bar(),d+a+r.bar(),59))return false;
    if(classify(q)>0&&!(candidates(q)&47))return false;
    return true;
 }
 bool centroid(){
    auto sq=[](Range t){L x=max(I(0),max(t.lo,-t.hi));return x*x;};
    if(18*sq(d.x)+6*sq(d.y)+6*sq((d.x+d.x)+q.x)+2*sq(q.y)>=3*L(S)*S)return false;
    // Im centroid(hQ) is affine parameter in [-1,1].
    I lo=0,ld=1,hi=1,hd=1;
    Range slack=H-nth(5,48);
    auto points=[&](Range y){
       Point b={-(d.x+d.x),y},u=r.bar()*(b-q);
       return array<Point,3>{b,d+u,d-u};
    };
    auto a=points(-one),b=points(one);
    for(int i=0;i<3;i++)for(Point n:v){
       I x=(a[i].x*n.x+a[i].y*n.y+slack).hi;
       I y=(b[i].x*n.x+b[i].y*n.y+slack).hi;
       if(x<0&&y<0)return false;
       if(x<0&&L(-x)*ld>L(y-x)*lo){lo=-x;ld=y-x;}
       if(y<0&&L(x)*hd<L(x-y)*hi){hi=x;hd=x-y;}
       if(L(lo)*hd>L(hi)*ld)return false;
    }
    return true;
 }
 bool vertices(){
    int masks[3];
    for(int j=0;j<3;j++){
       masks[j]=candidates(v[j]);if(!masks[j])return false;
    }
    int compat[5][5]{};
    for(int j=0;j<5;j++){
       int k=(j+2)%5;
       for(int f=0;f<2;f++){
          Point t=v[j]+v[k];Point D=f?d.bar():d;
          auto diff=t-(D+D);
          if(diff.x.lo<=0&&diff.x.hi>=0&&diff.y.lo<=0&&diff.y.hi>=0)
             compat[j][k]|=1<<f;
       }
    }
    auto both=[&](int j,int a,int b){
       if(a==b)return false;
       if(a>=4||b>=4||(a^b)!=2)return true;
       return bool(compat[j][(j+2)%5]&(1<<(a%2)));
    };
    for(int m0=masks[0];m0;m0&=m0-1){
       int a=__builtin_ctz(m0);
       for(int m1=masks[1];m1;m1&=m1-1){
          int b=__builtin_ctz(m1);
          for(int m2=masks[2];m2;m2&=m2-1){
             int c=__builtin_ctz(m2);
             if(!both(0,a,c)||!both(0,a^1,c)||!both(1,b,c^1))continue;
             return true;
          }
       }
    }
    return false;
 }
 int check(int gran){
   if(!vertices())return 1;
   Orbit orb(d,q);
   static bool saved=false;
   static Z hit;
   if(saved&&orb.bad(hit,4,16))return 7;
   if(!candidates(Point{-H,{}})||!centroid())return 5;
   for(int j=0;j<3;j++)if(orb.bad(vertex[j],3,8))return 2;
   if(gran>=2){
     if(!axes(gran))return 8;
     for(int j=0;j<3;j++)if(!segment(v[j],v[j+1]))return 4;
   }
   auto tryit=[&](Z p,int cap,int fuel){
       if(!orb.bad(p,cap,fuel))return false;
       hit=p;saved=true;return true;
   };
   if(gran>=2){
      for(int k:{4,5,3,6,2,7,8,9}){
         if(gran<8&&k!=4&&k!=3)continue;
         for(int j:{1,2,0}){
            Range t=one-Range(S>>k,S>>k);
            if(tryit(vertex[j].scale(t),1,10))return 4;
         }
      }
   }
   for(int g=2;g<=gran;g*=2){
      for(int j=0;j<3;j++)for(int i=1;i<g;i+=2){
        if(j==2&&2*i>g)continue;
        Z p=vertex[j].scale(nth(g-i,g)).plus(vertex[j+1].scale(nth(i,g)));
        if(tryit(p,2,9))return 3;
      }
   }
   if(gran>=16){
     for(int a=1;a<16;a++){
        for(int b=0;b<16-a;b++)for(int j:{0,1,2}){
           Z p=vertex[j].scale(nth(a,16)).plus(vertex[j+1].scale(nth(b,16)));
           if(tryit(p,2,12))return 7;
        }
     }
   }
   return 0;
 }
};
long long counts[81],sum,mcount;int deepest=0,maxdepth=60,grid=8,show=10;
bool walk(Box b,int dep){
    sum++;
    if(dep>deepest)deepest=dep;
    if(sum%10000==0)cerr<<"step "<<sum<<" "<<dep<<" "<<deepest<<" "<<mcount<<" d="<<(double)b.d.lo/S<<" q="<<(double)b.x.lo/S<<","<<(double)b.y.lo/S<<" u="<<(double)b.u.lo/S<<" w="<<(double)b.w.lo/S<<endl;
    Solver a(b);int index=dep+(chart?5:0);
    int v=a.check(index<20?1:index<32?2:index<42?4:index<50?8:grid);
    if(v){counts[dep]++;return true;}
    if(dep>=maxdepth){
       if(++mcount<=show){
          cout<<"unknown "<<dep;
          for(auto t:{b.d,b.x,b.y,b.u,b.w})cout<<' '<<double(t.lo)/S<<' '<<double(t.hi)/S;
          cout<<endl;
       }
       return false;
    }
    Range* ptr[]={&b.d,&b.x,&b.y,&b.u,&b.w};int k=0;
    for(int i=1;i<5;i++)if(ptr[i]->len()*(i==3?2:1)>ptr[k]->len()*(k==3?2:1))k=i;
    Range& t=*ptr[k];I l=t.lo,h=t.hi,m=(l+h)/2;
    t.hi=m;bool ok=walk(b,dep+1);t.hi=h;t.lo=m;
    if(mcount>=show)return false;
    return walk(b,dep+1)&&ok;
}
int main(int argc,char**argv){
 constants();for(int i=0;i<5;i++)for(int j=0;j<5;j++)vertex[i].x[j]=v[(i+j)%5].x;
 if(argc>1)maxdepth=atoi(argv[1]);if(argc>2)grid=atoi(argv[2]);
 if(argc>3)show=atoi(argv[3]);
 Range r(-2*S,2*S);
 Box b={{-S,S},r,r,{0,S}};
 if(argc>4)model=atoi(argv[4]);
 model=2;
 if(model==2){b.w={-S/2,S/2};b.d={-S/4,S/4};}
 else b.d={-S/4,S/4};
 chart=argc>4?atoi(argv[4]):0;
 if(chart==1||chart==2)b.u={};
 if(chart==20)b.w={S/4,S/4};
 if(chart==21)b.w={-S/4,-S/4};
 if(chart==22){b.w={S/8,S/8};}
 if(chart==23){b.w={S/32,S/32};}
 if(chart==24){b.w={S/512,S/512};}
 if(chart==3)b.y={};
 if(chart==4)b.w={S/4,S/2};
 if(chart==5)b.w={S/8,S/4};
 if(chart==6)b.w={S/16,S/8};
 if(chart==7)b.w={0,S/16};
 if(chart==8)b.w={0,S/512};
 if(chart==9)b.u={};
 if(chart==10)b.w={};
 if(chart==11)b.u={S,S};
 if(chart==12){b.u={};b.w={};}
 if(chart==13){b.d={};}
 if(chart==14){b.x={};}
 if(chart==15){b.y={}; b.w={};}
 if(chart==16){b.w={S/4,S/2}; b.u={};}
 if(chart==17){b.w={0,S/64}; b.u={};}
 if(chart==18){b.w={-S/128,S/128}; b.u={};}
 if(chart==19){b.d={-S/4,-S/8};b.x={S/4,S/2};b.y={S/8,S/4};b.u={S/2,5*S/8};b.w={};}
 bool ok=walk(b,0);
 cout<<"boxes "<<sum<<" depth "<<deepest<<" missing "<<mcount<<" verified "<<ok<<endl;
}
