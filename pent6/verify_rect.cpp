// Common rectangle orbit plus mirror pair in a regular pentagon.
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
int model=0; // 0 for aligned reflection axes, 1 for axes at +/-45 degrees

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
// 1 provably interior, -1 provably exterior, 0 undecided.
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
 Range d,x,y,u;
 Point root()const{
   auto c=[](I n,int up){L a=L(S)*S-L(n)*n,b=L(S)*S+L(n)*n;return I((a*S+(up?b-1:0))/b);};
   auto s=[](I n,int up){L a=2*L(S)*n,b=L(S)*S+L(n)*n;return I((a*S+(up?b-1:0))/b);};
   return {{c(u.hi,0),c(u.lo,1)},{s(u.lo,0),s(u.hi,1)}};
 }
};
struct Solver{
 Point d,q,r,g;
 Solver(Box b):d({b.d,{}}),q({b.x,b.y}),r(b.root()),g(model==1?Point{-r.y,-r.x}:r.bar()){}
 Point move(Point z,int k)const{
   switch(k){
    case 0:return d+(d-z);
    case 1:return q+r*(z-d);
    case 2:return d+r.bar()*(z-q);
    case 3:return q.bar()+g*(z-d.bar());
    case 4:return d.bar()+g.bar()*(z-q.bar());

   }
   abort();
 }
 struct State{
    Point p;
    int loc,role,mask;
    int to[5];
    array<array<int,3>,6> tr;
    int prev=-1,step=-1;
 };
 inline static vector<State> pts;
 int add(Point z,int loc){
    int i=pts.size();
    pts.push_back({z,loc,-1,-1,{-1,-1,-1,-1,-1},{}});
    return i;
 }
 // The only point identifications used are inverse cancellations.
 int to(int i,int k){
   int j=pts[i].to[k];if(j>=0)return j;
   Point p=move(pts[i].p,k);
   // Cancel d when evaluating h_f J or J h_f^{-1} in two steps.
   int h=pts[i].step;
   if(h>=0){
      Point z=pts[pts[i].prev].p;
      if(h==0&&k==1)p=q-r*(z-d);
      if(h==2&&k==0)p=d-r.bar()*(z-q);
      if(h==0&&k==3)p=q.bar()-g*(z-d.bar());
      if(h==4&&k==0)p=d.bar()-g.bar()*(z-q.bar());
   }
   j=add(p,classify(p));pts[j].prev=i;pts[j].step=k;pts[i].to[k]=j;pts[j].to[k==0?0:(k%2?k+1:k-1)]=i;
   return j;
 }
 // Select one of roles 0..5, then require roles f, f+2, f+4
 // at the three corresponding points.
 int allowed(int i){
   if(pts[i].mask>=0)return pts[i].mask;
   int mask=0;
   auto quarter=[&](int u){
     if(model!=1)return true;
     Point z=pts[u].p-d;
     Point a={-z.y,z.x};
     return classify(d+a)>=0&&classify(d-a)>=0;
   };
   for(int r=0;r<6;r++){
      int a,b,c,f=r%2;
      if(r<4){
        int l=to(i,0);if(pts[l].loc<0||!quarter(i))continue;
        a=r<2?i:l;b=r<2?l:i;c=to(a,1+2*f);
        if(pts[c].loc<0)continue;
      }else{
        c=i;a=to(c,2+2*f);if(pts[a].loc<0)continue;
        b=to(a,0);if(pts[b].loc<0||!quarter(a))continue;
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
 // A positive result means that role r at the anchor is impossible.
 bool blocked(int r,int limit){
   for(int i:queue)pts[i].role=-1;
   queue.clear();take(0,r);
   for(int k=0;k<(int)queue.size();k++){
      if(k>=3*limit)return false;
      int i=queue[k];
      if(pts[i].role>=4){
         int j=to(i,0);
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
 // A vertex in the four-piece set satisfies V; in one of
 // the two other pieces it satisfies Y with the corresponding sign.
 bool V(Point p){
    Point t=p-d;
    if(classify(d-t)<0)return false;
    if(model==1){Point u={-t.y,t.x};if(classify(d+u)<0||classify(d-u)<0)return false;}
    for(int f:{0,1}){
       Point a=(f?g:r)*t,b=f?q.bar():q;
       if(classify(b+a)>=0||classify(b-a)>=0)return true;
    }
    return false;
 }
 bool Y(Point p,int f){
    Point t=f?g.bar()*(p-q.bar()):r.bar()*(p-q);
    if(classify(d+t)<0||classify(d-t)<0)return false;
    if(model==1){Point u={-t.y,t.x};if(classify(d+u)<0||classify(d-u)<0)return false;}
    return true;
 }
 int check(int gran){
   static Point hit;
   static bool saved=false;
   static const Point probe=v[1].scale(nth(2,16))+v[2].scale(nth(13,16));
   bool a=Y(v[1],0),b=Y(v[1],1);
   if(!a&&!b)return 1;
   if(!(V(v[0])&&((a&&Y(v[2],0))||(b&&Y(v[2],1))))&&
      !(Y(v[0],0)&&Y(v[0],1)&&V(v[2])))return 1;
   if(saved&&bad(hit,4,8))return 8;
   for(int j=0;j<3;j++){
      if(bad(v[j],2,6))return 2;
   }
   if(gran>=2){
      if(bad(probe,4,8))return 5;
      for(int k:{4,5,3,6,2,7,8,9}){
         if(gran<8&&k!=4&&k!=3)continue;
         for(int j:{1,2,0}){
            Range t=one-Range(S>>k,S>>k);
            Point p=v[j].scale(t);if(bad(p,2,8)){hit=p;saved=true;return 4;}
         }
      }
   }
   for(int g=2;g<=gran;g*=2){
      for(int j=0;j<3;j++)for(int i=1;i<g;i+=2){
        if(j==2&&2*i>g)continue;
        Point p=v[j].scale(nth(g-i,g))+v[j+1].scale(nth(i,g));
        if(bad(p,2,7)){hit=p;saved=true;return 3;}
      }
   }
   if(gran>=32){
     for(int a=1;a<16;a++){
        for(int b=0;b<16-a;b++)for(int j:{0,1,2}){
           Point p=v[j].scale(nth(a,16))+v[j+1].scale(nth(b,16));
           if(bad(p,4,8)){hit=p;saved=true;return 7;}
        }
     }
   }
   return 0;
 }
};
long long boxes,leaves;
int deepest;
void walk(Box b,int dep){
    boxes++;
    if(boxes%100000==0)cerr<<model<<" "<<boxes<<" "<<deepest<<" d="<<double(b.d.lo)/S<<" x="<<double(b.x.lo)/S<<" y="<<double(b.y.lo)/S<<" u="<<double(b.u.lo)/S<<endl;
    deepest=max(deepest,dep);
    Solver solver(b);
    if(solver.check(dep<18?1:dep<28?2:dep<36?4:dep<48?8:32)){leaves++;return;}
    if(dep>=80){
       cerr.precision(15);
       for(auto p:{b.d,b.x,b.y,b.u})cerr<<double(p.lo)/S<<" "<<double(p.hi)/S<<" ";
       cerr<<endl;
       assert(false);
    }
    Range* ptr[]={&b.d,&b.x,&b.y,&b.u};
    int k=0;
    for(int i=1;i<4;i++)if(ptr[i]->len()*(i==3?2:1)>ptr[k]->len()*(k==3?2:1))k=i;
    Range& t=*ptr[k];I l=t.lo,h=t.hi,m=(l+h)/2;
    assert(l<m&&m<h);
    t.hi=m;walk(b,dep+1);
    t.hi=h;t.lo=m;walk(b,dep+1);
}
int main(){
    constants();
    Range q(-2*S,2*S);
    for(model=0;model<=1;model++){
       boxes=leaves=deepest=0;
       walk({{-S/4,S/4},q,q,{0,S}},0);
       assert(boxes==2*leaves-1);
       cout<<"model "<<model<<" boxes "<<boxes<<" leaves "<<leaves
           <<" depth "<<deepest<<" verified"<<endl;
    }
}
