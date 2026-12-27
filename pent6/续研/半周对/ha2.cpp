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
struct Solver{
 Point d,q,r,g;
 Solver(Box b):d({b.d,b.w}),q({b.x,b.y}),r(b.root()),g(model==1?Point{-r.y,-r.x}:r.bar()){}
 Point move(Point z,int k)const{
   switch(k){
    case 0:return d+(d-z);
    case 1:return q+r*(z-d);
    case 2:return d+r.bar()*(z-q);
    case 3:return q.bar()+g*(z-d.bar());
    case 4:return d.bar()+g.bar()*(z-q.bar());
    case 5:return d.bar()+(d.bar()-z);
   }
   abort();
 }
 struct State{
    Point p;
    int loc,role,mask;
    int to[6];
    array<array<int,3>,6> tr;
    int prev=-1,step=-1;
 };
 inline static vector<State> pts;
 int add(Point z,int loc){
    int i=pts.size();
    pts.push_back({z,loc,-1,-1,{-1,-1,-1,-1,-1,-1},{}});
    return i;
 }
 int to(int i,int k){
   int j=pts[i].to[k];if(j>=0)return j;
   Point p=move(pts[i].p,k);
   // Cancel d when evaluating h_f J or J h_f^{-1} in two steps.
   int h=pts[i].step;
   if(h>=0){
      Point z=pts[pts[i].prev].p;
      if(h==0&&k==1)p=q-r*(z-d);
      if(h==2&&k==0)p=d-r.bar()*(z-q);
      if(h==5&&k==3)p=q.bar()-g*(z-d.bar());
      if(h==4&&k==5)p=d.bar()-g.bar()*(z-q.bar());
   }
   j=add(p,classify(p));pts[j].prev=i;pts[j].step=k;pts[i].to[k]=j;pts[j].to[k==0||k==5?k:(k%2?k+1:k-1)]=i;
   return j;
 }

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
 int allowed(int i){
   if(pts[i].mask>=0)return pts[i].mask;
   int mask=0;int pre=candidates(pts[i].p);
   auto quarter=[&](int u){
     if(model!=1)return true;
     Point z=pts[u].p-d;
     Point a={-z.y,z.x};
     return classify(d+a)>=0&&classify(d-a)>=0;
   };
   for(int r=0;r<6;r++){
      if(!(pre>>r&1))continue;
      int a,b,c,f=r%2;
      if(r<4){
        int l=to(i,(model==2&&f)?5:0);if(pts[l].loc<0||!quarter(i))continue;
        a=r<2?i:l;b=r<2?l:i;c=to(a,1+2*f);
        if(pts[c].loc<0)continue;
      }else{
        c=i;a=to(c,2+2*f);if(pts[a].loc<0)continue;
        b=to(a,(model==2&&f)?5:0);if(pts[b].loc<0||!quarter(a))continue;
      }
      pts[i].tr[r]={a,b,c};
      mask|=1<<r;
   }
   pts[i].mask=mask;return mask;
 }
 inline static vector<int> queue;
 int remain(int i){
   int m=allowed(i);
   for(int k=m;k;k&=k-1){
      int a=__builtin_ctz(k),role=a%2;
      for(int v:pts[i].tr[a]){
         if(pts[v].role>=0&&pts[v].role!=role){m^=1<<a;break;}
         role+=2;
      }
   }
   return m;
 }
 void take(int i,int r){
   int role=r%2;
   for(int v:pts[i].tr[r]){
     assert(pts[v].role<0||pts[v].role==role);
     if(pts[v].role<0){pts[v].role=role;queue.push_back(v);}
     role+=2;
   }
 }
 bool blocked(int r,int limit){
   for(int i:queue)pts[i].role=-1;
   queue.clear();take(0,r);
   for(int k=0;k<(int)queue.size();k++){
      if(k>=3*limit)return false;
      int i=queue[k];
      for(int step:{0,5}){
         int j=to(i,step);
         if(pts[j].loc==1&&pts[j].role<0){
            int m=remain(j);if(!m)return true;
            if(!(m&(m-1)))take(j,__builtin_ctz(m));
         }
      }
      for(int a=allowed(i);a;a&=a-1){
         auto tr=pts[i].tr[__builtin_ctz(a)];
         for(int j:tr){
            if(pts[j].loc!=1||pts[j].role>=0)continue;
            int m=remain(j);if(!m)return true;
            if(!(m&(m-1)))take(j,__builtin_ctz(m));
         }
      }
   }
   return false;
 }
 bool bad(Point p,int maxroot=6,int limit=10){
   pts.clear();queue.clear();add(p,1);
   int m=allowed(0);
   if(__builtin_popcount(m)>maxroot)return false;
   for(int k=m;k;k&=k-1)if(!blocked(__builtin_ctz(k),limit))return false;
   return true;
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
   static bool saved=false;
   static Point hit;
   if(saved&&bad(hit,4,8))return 7;
   if(!candidates(Point{-H,{}})||!centroid())return 5;
   if(gran>2)for(int j=0;j<3;j++)if(!segment(v[j],v[j+1]))return 4;
   if(!axes(gran))return 8;
   static const Point probe=v[1].scale(nth(2,16))+v[2].scale(nth(13,16));
   if(gran>=2&&bad(probe,4,8))return 9;
   for(int j=0;j<3;j++){
      if(__builtin_popcount(candidates(v[j]))<=2&&bad(v[j],2,6))return 2;
   }
   if(gran>=2){
      for(int k:{4,5,3,6,2,7,8,9}){
         if(gran<8&&k!=4&&k!=3)continue;
         for(int j:{1,2,0}){
            Range t=one-Range(S>>k,S>>k);
            Point p=v[j].scale(t);
            if(__builtin_popcount(candidates(p))<=2&&bad(p,2,8)){hit=p;saved=true;return 4;}
         }
      }
   }
   for(int g=2;g<=gran;g*=2){
      for(int j=0;j<3;j++)for(int i=1;i<g;i+=2){
        if(j==2&&2*i>g)continue;
        Point p=v[j].scale(nth(g-i,g))+v[j+1].scale(nth(i,g));
        if(__builtin_popcount(candidates(p))<=2&&bad(p,2,7)){hit=p;saved=true;return 3;}
      }
   }
   if(gran>=16){
     for(int a=1;a<16;a++){
        for(int b=0;b<16-a;b++)for(int j:{0,1,2}){
           Point p=v[j].scale(nth(a,16))+v[j+1].scale(nth(b,16));
           if(__builtin_popcount(candidates(p))<=3&&bad(p,3,8)){hit=p;saved=true;return 7;}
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
    if(sum%100000==0)cerr<<"step "<<sum<<" "<<dep<<" "<<deepest<<" "<<mcount<<" d="<<(double)b.d.lo/S<<" q="<<(double)b.x.lo/S<<","<<(double)b.y.lo/S<<" u="<<(double)b.u.lo/S<<" w="<<(double)b.w.lo/S<<endl;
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
 constants();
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
