// The base solver is generated from oddsmall/verify_prime_ap.cpp by run.py.
#include "common.hpp"
constexpr int Sides=AP_SIDES, Count=Sides+1, Half=Sides/2;
static_assert(11<=Sides&&Sides<=31&&Sides%2);
struct Tangents:Cover{
  using Cover::Cover;
  I tested=0,byCorner=0;
#ifdef AP_HARMONIC
  I byIntegral=0,tries=0;
  // See projection.py. The polynomial covers the entire last angular band.
  bool integral(const Box& b){
      ++tries;
      I c=b.m[0],r=b.d[0],x=c+b.m[1],s=r+b.d[1],y=b.m[2],t=b.d[2];
      return y>t&&100*(c-r)>=-10*(y-t)&&100*(c+r)<=7*(y-t)
             &&100*(x-s)>=-18*(y-t)&&100*(x+s)<=-15*(y+t);
  }
#endif
  struct Mark {
      I lo,hi; // Support axis in steps, denominator (2*h*H).
      int e;
      bool ok(const Mark& b,I denom,bool ordinary) const {
          bool mixed=(lo==hi)!=(b.lo==b.hi);
          // An overlap forces the two vertices at the same point of W.
          // In the exceptional class X-Y is impossible. In the ordinary
          // class Y-Y is impossible unless the support labels coincide.
          bool reject=ordinary?(!mixed&&lo==hi):mixed;
          I period=Sides*denom;
          auto mod=[&](I x){return (x%period+period)%period;};
          auto diff=[&](Mark x,Mark y){
              I t=mod(x.lo-y.hi);
              I end=t+(x.hi-x.lo)+(y.hi-y.lo);
              if((x.lo==x.hi)!=(y.lo==y.hi))return end<=denom;
              return t>0&&end<denom;
          };
          if(diff(*this,b))return !reject&&e==1&&b.e==-1;
          if(diff(b,*this))return !reject&&b.e==1&&e==-1;
          return true;
      }
  };
  using Labels=vector<Mark>;
  struct Var{
      Labels flag;
      array<unsigned,Count> compatible{};
  };
  struct State{
      array<vector<Var>,Count> tab;
      array<unsigned,Count> bits{};
      I denom;bool ordinary;
      void add(int j,Labels v,bool plusOnly){
          must(0<=j&&j<=Half&&!v.empty());
          for(int k:{2*j,2*j+1}){
              if(plusOnly&&k==2*j+1)break;
              bool ok=true;
              for(auto a:v)for(auto b:v)if(!a.ok(b,denom,ordinary))ok=false;
              if(ok){
                 must(tab[k].size()<30);
                 bits[k]|=1u<<tab[k].size();
                 tab[k].push_back({v,{}});
              }
              for(auto&x:v)x.e*=-1;
          }
      }
      bool solve(array<unsigned,Count> b,int&steps){
          if(++steps>500)return true;
          bool changed=true;
          while(changed){
             changed=false;
             for(int j=0;j<Count;j++){
                for(unsigned t=b[j];t;t&=t-1){
                    auto&z=tab[j][__builtin_ctz(t)];
                    for(int l=0;l<Count;l++)if(!(z.compatible[l]&b[l])){
                        b[j]&=~(t&-t);changed=true;break;
                    }
                }
                if(!b[j])return false;
             }
          }
          int best=100,k=-1;
          for(int j=0;j<Count;j++){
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
          for(int j=0;j<Count;j++)for(auto&u:tab[j]){
              for(int l=0;l<Count;l++)for(int k=0;k<int(tab[l].size());k++){
                  auto&v=tab[l][k];
                  bool ok=true;
                  for(auto a:u.flag)for(auto b:v.flag)if(!a.ok(b,denom,ordinary))ok=false;
                  if(ok)u.compatible[l]|=1u<<k;
              }
          }
          int steps=0;
          return solve(bits,steps);
      }
  };
  bool corner(const Box& b){
     ++tested;
     I lo=Sides*s.h*(b.m[3]-b.d[3]),hi=Sides*s.h*(b.m[3]+b.d[3]);
     for(I k=lo;k<hi;){
         I r=min(hi,(k/(2*H)+1)*(2*H));
         if(!piece(b,k,r,true)||!piece(b,k,r,false))return false;
         k=r;
     }
     return true;
  }
  bool piece(const Box& b,I lo,I hi,bool ordinary){
     must(lo<hi);
     const int h=s.h;
     I denom=2*h*H;
     State g;g.denom=denom;g.ordinary=ordinary;
     init(b,0.);
     if(!tab||tab->a!=b.m[3])tab.reset(new Trig(s,b.m[3]));
     I rad=(b.d[3]*315+99)/100;
     for(int j=0;j<=Half;j++){
        for(int side:{0,1,-1}){
            bool x=side!=0;
            int i=side<0?(Sides-j)%Sides:j;
            Finder::Q root={polar(1.,2*pi*i/Sides)-s.c,2,0,-1};
            if(x)root=s.child(root,2*h);
            int8_t memo[3][96]={};
            auto pass=[&](int kind,int k){
                auto &a=memo[kind][k];
                if(a)return a>0;
                if(!x&&!kind&&k&&ordinary){
                    // Moving p_i around c, the line of possible images
                    // meets the polygon only at the conjugate vertex.
                    int t=(Sides*s.step*k+2*i*h)%(Sides*h);
                    if(min(t,Sides*h-t)<h){a=-1;return false;}
                }
                auto q=kind?s.child(root,(kind-1)*h+k):root;
                if(x&&kind==1&&k==0)return true;
                C w=s.c+s.w[k]*q.z;
                int l=-1;double best=0;
                for(int r=0;r<Sides;r++){
                    double d=real(w*s.normals[r])-s.ap;
                    if(d>best)l=r,best=d;
                }
                if(l>=0&&Plane(*tab,{0,0,i},{q.id,k,0,l},l).covers(b,rad)){a=-1;return false;}
                a=1;return true;
            };
            auto mark=[&](int k,int e)->Mark{
               I angle=e*(j*denom+I(2)*Sides*H*s.step*k);
               return {angle,angle,e};
            };
            auto add=[&](Labels q,bool needsNext){
               if(x){
                  q={{i*denom-hi,i*denom-lo,side}};
               }
               must(q.size()==(x?1:2));
               // A step between one and two sides excludes L_1 toward the preceding vertex.
               g.add(j,q,Sides*s.step>h&&Sides*s.step<2*h&&!x&&j==Half&&needsNext);
            };
            for(int k:{0,1,h-1}){
                if(x&&k)continue;
                if(pass(0,k)&&pass(0,(k+h-1)%h)&&pass(0,(k+1)%h)&&pass(1,k)&&pass(2,k))
                    add({mark(k,1),mark(k,-1)},k!=h-1);
            }
            if(!x&&h>Sides)continue;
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
#ifdef AP_HARMONIC
       if(integral(b)){++byIntegral;++leaves;return;}
#endif
       int r=0;
       for(int i=1;i<4;i++)if(b.d[i]*(1+3*(i==3))>b.d[r]*(1+3*(r==3)))r=i;
       I w=b.d[r]*(1+3*(r==3));
       if(knownBox(b)){leaves++;return;}
       if(w<=H/100&&corner(b)){++byCorner;++leaves;return;}
       int status=explore(b,w);
       if(status==2){leaves++;return;}
       if(status){
          int j=known.front().axis(b);
          if(b.d[j]>4&&b.d[j]*(1+3*(j==3))*8>=w)r=j;
       }
       // Extra bisections and seeds only after the original search ran out.
       // Each trial still has to cover the entire closed box.
       if(Sides>=29&&w<=8){
          init(b,0.000009);
          for(int i=240;i<1200;i++){
             if(trial(seeds[i],4,b,b)==2){++leaves;return;}
          }
       }
       if(b.d[r]%2||w<=(Sides>=29?4:32)){show(b,dep,w);throw logic_error("open");}
       b.d[r]/=2;
       b.m[r]-=b.d[r]; visit2(b,dep+1);
       b.m[r]+=2*b.d[r]; visit2(b,dep+1);
  }
};

int main(int argc,char**argv){
#ifdef AP_TANGENT_SUBBAND
   must(argc==6);
   int h=atoi(argv[1]),step=atoi(argv[2]),beta=atoi(argv[3]),k=atoi(argv[4]),m=atoi(argv[5]);
   must(0<=k&&k<m&&m<=H/2&&H%(2*m)==0);
   must(Sides==29&&beta==0&&((h==75&&step==31)||(h==18&&step==5)));
#ifdef AP_HARMONIC
   must(h==18&&step==5&&256*k>=141*m&&256*(k+1)<=142*m);
#endif
   Tangents z(Sides,h,step,beta);
   z.visit2({{0,0,0,(2*k+1)*H/(2*m)},{H,2*H,H,H/(2*m)}},0);
   I total=z.made+z.byCorner;
#ifdef AP_HARMONIC
   total+=z.byIntegral;
#endif
   printf("n=%d h=%d step=%d beta=%d v=%d/%d boxes=%lld certificates=%lld",Sides,h,step,beta,k,m,(long long)z.leaves,(long long)total);
#else
#ifdef AP_HARMONIC
#error AP_HARMONIC requires AP_TANGENT_SUBBAND
#endif
   must(argc==5);
   int h=atoi(argv[1]),step=atoi(argv[2]),beta=atoi(argv[3]),k=atoi(argv[4]);
   must(0<=k&&k<16&&h<3*Sides);
   Tangents z(Sides,h,step,beta);
   if(h>Sides&&h!=27&&h!=30&&h!=36){
      z.run(k,16);
      return 0;
   }
   z.visit2({{0,0,0,(2*k+1)*H/32},{H,2*H,H,H/32}},0);
   printf("n=%d h=%d step=%d beta=%d v=%d/16 boxes=%lld certificates=%lld",Sides,h,step,beta,k,(long long)z.leaves,(long long)(z.made+z.byCorner));
#endif
   for(int j=0;j<10;j++)if(z.attempt[j])printf(" %d:%lld/%lld",j,(long long)z.hits[j],(long long)z.attempt[j]);
   printf(" 10:%lld/%lld",(long long)z.byCorner,(long long)z.tested);
#ifdef AP_HARMONIC
   printf(" 11:%lld/%lld",(long long)z.byIntegral,(long long)z.tries);
#endif
   puts("");
}
