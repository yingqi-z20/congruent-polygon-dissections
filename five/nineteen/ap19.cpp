// Additional vertex checks for the 19-gon, adapted from ../seventeen/ap17.cpp.
// The original main is never called. Renaming it removes the special
// implicit return of a C++ main, which would otherwise produce a warning.
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main old_ap_main
#include "../../oddsmall/verify_prime_ap.cpp"
#undef main
#pragma GCC diagnostic pop
struct Tangents:Cover{
  using Cover::Cover;
  I tested=0,byCorner=0,byNear=0;
  bool edgeRule=false;
  // Section on the limiting rotation of Q. The endpoints are included.
  bool near(const Box& b)const{
    if(s.step!=1||s.beta!=0)return false;
    if(s.h==18){
       const I a[4]={-106,210,-18,1672};
       for(int j=0;j<4;j++)
          if(abs(2000*b.m[j]-a[j]*H)+2000*b.d[j]>(j==3?1:2)*H)return false;
       return true;
    }
    if(s.h!=15)return false;
    const I a[4]={-212,421,-35,814};
    for(int j=0;j<4;j++)
       if(abs(1000*b.m[j]-a[j]*H)+1000*b.d[j]>(j==3?2:3)*H)return false;
    return true;
  }
  struct Mark {
      I lo,hi; // Support axis in steps, denominator (2*h*H).
      int e;
      bool ok(const Mark& b,I denom) const {
          I period=19*denom;
          auto mod=[&](I x){return (x%period+period)%period;};
          auto diff=[&](Mark x,Mark y){
              I t=mod(x.lo-y.hi);
              I end=t+(x.hi-x.lo)+(y.hi-y.lo);
              if((x.lo==x.hi)!=(y.lo==y.hi))return end<=denom;
              return t>0&&end<denom;
          };
          if(diff(*this,b))return e==1&&b.e==-1;
          if(diff(b,*this))return b.e==1&&e==-1;
          return true;
      }
  };
  using Labels=vector<Mark>;
  struct Var{
      Labels flag;
      array<unsigned,20> compatible{};
  };
  struct State{
      array<vector<Var>,20> tab;
      array<unsigned,20> bits{};
      I denom;
      void add(int j,Labels v,bool plusOnly){
          must(0<=j&&j<=9&&!v.empty());
          for(int k:{2*j,2*j+1}){
              if(plusOnly&&k==2*j+1)break;
              bool ok=true;
              for(auto a:v)for(auto b:v)if(!a.ok(b,denom))ok=false;
              if(ok){
                 must(tab[k].size()<30);
                 bits[k]|=1u<<tab[k].size();
                 tab[k].push_back({v,{}});
              }
              for(auto&x:v)x.e*=-1;
          }
      }
      bool solve(array<unsigned,20> b,int&steps){
          if(++steps>500)return true;
          bool changed=true;
          while(changed){
             changed=false;
             for(int j=0;j<20;j++){
                for(unsigned t=b[j];t;t&=t-1){
                    auto&z=tab[j][__builtin_ctz(t)];
                    for(int l=0;l<20;l++)if(!(z.compatible[l]&b[l])){
                        b[j]&=~(t&-t);changed=true;break;
                    }
                }
                if(!b[j])return false;
             }
          }
          int best=100,k=-1;
          for(int j=0;j<20;j++){
              int n=__builtin_popcount(b[j]);
              if(n>1&&n<best)best=n,k=j;
          }
          if(k<0)return true;
          for(unsigned t=b[k];t;t&=t-1){
             b[k]=t&-t;
             if(solve(b,steps))return true;
          }
          return false;
      }
      bool possible(){
          for(int j=0;j<20;j++)for(auto&u:tab[j]){
              for(int l=0;l<20;l++)for(int k=0;k<int(tab[l].size());k++){
                  auto&v=tab[l][k];
                  bool ok=true;
                  for(auto a:u.flag)for(auto b:v.flag)if(!a.ok(b,denom))ok=false;
                  if(ok)u.compatible[l]|=1u<<k;
              }
          }
          int steps=0;
          return solve(bits,steps);
      }
  };
  bool corner(const Box& b){
     ++tested;
     I lo=19*s.h*(b.m[3]-b.d[3]),hi=19*s.h*(b.m[3]+b.d[3]);
     for(I k=lo;k<hi;){
         I r=min(hi,(k/(2*H)+1)*(2*H));
         if(!piece(b,k,r))return false;
         k=r;
     }
     return true;
  }
  bool piece(const Box& b,I lo,I hi){
     must(lo<hi);
     const int h=s.h;
     I denom=2*h*H;
     State g;g.denom=denom;
     init(b,0.);
     if(!tab||tab->a!=b.m[3])tab.reset(new Trig(s,b.m[3]));
     I rad=(b.d[3]*315+99)/100;
     for(int j=0;j<=9;j++){
        for(int side:{0,1,-1}){
            bool x=side!=0;
            int i=side<0?(19-j)%19:j;
            Finder::Q root={polar(1.,2*pi*i/19)-s.c,2,0,-1};
            if(x)root=s.child(root,2*h);
            int8_t memo[3][64]={};
            auto pass=[&](int kind,int k){
                auto &a=memo[kind][k];
                if(a)return a>0;
                auto q=kind?s.child(root,(kind-1)*h+k):root;
                if(x&&kind==1&&k==0)return true;
                C w=s.c+s.w[k]*q.z;
                int l=-1;double best=0;
                for(int r=0;r<19;r++){
                    double d=real(w*s.normals[r])-s.ap;
                    if(d>best)l=r,best=d;
                }
                if(l>=0&&Plane(*tab,{0,0,i},{q.id,k,0,l},l).covers(b,rad)){a=-1;return false;}
                a=1;return true;
            };
            auto mark=[&](int k,int e)->Mark{
               I angle=e*(j*denom+I(2)*19*H*s.step*k);
               return {angle,angle,e};
            };
            auto add=[&](Labels q,bool needsNext){
               if(x){
                  q={{i*denom-hi,i*denom-lo,side}};
               }
               must(q.size()==(x?1:2));
               // At p9 the outgoing edge toward p8 cannot accompany L_1.
               g.add(j,q,edgeRule&&!x&&j==9&&needsNext);
            };
            for(int k:{0,1,h-1}){
                if(x&&k)continue;
                if(pass(0,k)&&pass(0,(k+h-1)%h)&&pass(0,(k+1)%h)&&pass(1,k)&&pass(2,k))
                    add({mark(k,1),mark(k,-1)},k!=h-1);
            }
            if(!x&&h>19)continue;
            int spec=x?s.mask[0]:63;
            for(int k=0;k<h&&spec;k++){
                if(!pass(0,k)){spec=0;break;}
                for(int a:{1,2})if(!pass(a,k))spec&=~s.mask[(a-1)*h+k];
            }
            for(int t=spec;t;t&=t-1){
                Labels q;
                for(int k:{0,1,h-1})for(int a:{1,2})
                    if(s.mask[(a-1)*h+k]&(t&-t))q.push_back(mark(k,a==1?1:-1));
                add(q,true);
            }
        }
        if(!g.bits[2*j]||!g.bits[2*j+1])return true;
     }
     return !g.possible();
  }
  void visit2(Box b,int dep){
       if(b.d[0]-b.m[0]<low){++leaves;return;}
       int r=0;
       for(int i=1;i<4;i++)if(b.d[i]*(1+3*(i==3))>b.d[r]*(1+3*(r==3)))r=i;
       I w=b.d[r]*(1+3*(r==3));
       if(near(b)){++byNear;++leaves;return;}
       if(knownBox(b)){leaves++;return;}
       if(w<=H/100&&corner(b)){++byCorner;++leaves;return;}
       int status=explore(b,w);
       if(status==2){leaves++;return;}
       if(status){
          int j=known.front().axis(b);
          if(b.d[j]>4&&b.d[j]*(1+3*(j==3))*8>=w)r=j;
       }
       if(b.d[r]%2||w<=32){show(b,dep,w);throw logic_error("open");}
       b.d[r]/=2;
       b.m[r]-=b.d[r]; visit2(b,dep+1);
       b.m[r]+=2*b.d[r]; visit2(b,dep+1);
  }
};

int main(int argc,char**argv){
   must(argc==5);
   int h=atoi(argv[1]),step=atoi(argv[2]),beta=atoi(argv[3]),k=atoi(argv[4]);
   must(0<=k&&k<16&&h<57);
   Tangents z(19,h,step,beta);
   z.edgeRule=h==18&&step==1&&k==1;
   if(h>18 && h!=27){
      z.run(k,16);
      return 0;
   }
   z.visit2({{0,0,0,(2*k+1)*H/32},{H,2*H,H,H/32}},0);
   printf("n=19 h=%d step=%d beta=%d v=%d/16 boxes=%lld certificates=%lld",h,step,beta,k,(long long)z.leaves,(long long)(z.made+z.byCorner+z.byNear));
   for(int j=0;j<10;j++)if(z.attempt[j])printf(" %d:%lld/%lld",j,(long long)z.hits[j],(long long)z.attempt[j]);
   printf(" 10:%lld/%lld",(long long)z.byCorner,(long long)z.tested);
   if(z.byNear)printf(" 11:%lld/%lld",(long long)z.byNear,(long long)z.byNear);
   puts("");
}
