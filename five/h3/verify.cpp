#include "exact.hpp"
#include "grid.hpp"
#include <deque>
#include <random>
#include <memory>
#include <cstdlib>
#include <ctime>
struct Cover{
    int n;
    // 仅影响寻找证书的次序与试探盒。最终覆盖始终对完整的 b 作严格检验。
#ifdef ORIGINAL_TRIAL
    bool reuse()const{return false;}
#else
    bool reuse()const{return n>=19;}
#endif
    vector<Point> seeds;
    deque<Cert> known;
    Finder s;
    mt19937_64 rnd{0x24913};
    unique_ptr<Trig> tab;
    int limit=9;
    I leaves=0,made=0,thin=0,attempt[MAXD+1]{},hits[MAXD+1]{},shown=0;
    Cover(int a):n(a),s(n){
       for(int f:{0,4,2,6,1,3,5,7})for(int i=0;i<=n/2;i++){
          C p=double(H-128)*polar(1.,2*pi*i/n)*((8.-f)+double(f)*polar(1.,2*pi/n))/8.;
          seeds.push_back({lround(p.real()),lround(p.imag())});
       }
       for(int j=0;j<12000;j++){
          // Keep the order of the two generator calls independent of
          // argument evaluation order. Only the proposal uses these draws.
          auto radius=rnd()%100000;
          auto angle=rnd()%100000;
          C p=polar(H*sqrt(double(radius+1)/100000.),pi*double(angle)/100000.);
          seeds.push_back({lround(p.real()),lround(p.imag())});
       }
    }
    bool knownBox(const Box& b){
       for(int i=0;i<int(known.size());i++)if(known[i].covers(b)){
          if(i>0)swap(known.front(),known[i]);
          return true;
       }
       return false;
    }
    void init(const Box& b,double e){
       s.start(double(b.m[0])/H,double(b.m[1])/H,double(b.m[2])/H,double(b.m[3])/H,e);
    }
    int trial(Point p,int d,const Box& b,const Box& q){
       ++attempt[d];
       if(!s.search(p,d))return 0;
       Cert k;
       if(!tab||tab->a!=b.m[3])tab.reset(new Trig(n,b.m[3]));
       if(!k.make(*tab,p,s.obs,q))return 0;
       bool ok=k.covers(b);
       if(reuse()&&d>=4)remember(p,d);
       known.push_front(std::move(k));if(known.size()>256)known.pop_back();
       ++made;++hits[d];
       return ok?2:1;
    }
    int space(const Box& b,const Box& q,I w){
       int cap=w>H/230?36:w>H/480?56:w>H/900?84:w>H/2000?140:w>H/4900?240:384;
       if(limit>9&&w<=64)cap=640;
       for(int N:{24,36,56,84,112,140,192,240,304,384,480,560,640}){
          if(N>cap)break;
          Space u(s);
          I high=0;Cert best;int level=0,count=0;
          u.go(N,limit,.84/N,360,[&](Point seed,int dep){
             ++attempt[dep];
             Cert k;
             if(!tab||tab->a!=b.m[3])tab.reset(new Trig(n,b.m[3]));
             if(!k.make(*tab,seed,s.obs,q))return false;
             ++count;I lo=1,hi=H/4;
             while(lo+1<hi){
                 I h=(lo+hi)/2;Box y=b;
                 y.d={h,h,h,h/2};
                 if(k.covers(y))lo=h;else hi=h;
             }
             if(lo>high)high=lo,best=std::move(k),level=dep;
             return high>max(w*7,H/120)||count>=20;
          });
          if(!high)continue;
          bool ok=best.covers(b);
          if(reuse())remember(best.seed,level);
          known.push_front(std::move(best));if(known.size()>256)known.pop_back();
          ++made;++hits[level];return ok?2:1;
       }
       return 0;
    }
    deque<pair<Point,int>> recent;
    void remember(Point z,int d){
       recent.push_front({z,d});if(recent.size()>28)recent.pop_back();
    }
    int explore(const Box& b,I w){
       Box q=b;
       if(reuse()){
           if(w>32)for(I&r:q.d)r/=(w>H/160?6:4);
       }else if(w>H/1300)for(I&r:q.d)r/=(w>H/160?5:3);
       double e=min(.12,double(w)/H);
       int r=n/2+1;
       if(knownBox(q)){++thin;return 1;}
       if(reuse()&&w<H/90){
           init(b,min(.06,e*1.4));
           for(size_t j=0;j<recent.size();j++){
              auto p=recent[j];
              if(p.second>5)continue;
              int f=trial(p.first,p.second,b,q);
              if(f)return f; // 只有成功时才修改 recent
           }
       }
       for(int it=0;it<2;it++){
           init(b,it?max(.000006,e*.23):e);
           for(int i=0;i<r*(it?3:1);i++){
              int f=trial(seeds[i],1,b,q);
              if(f)return f;
           }
           if(w>H/12)continue;
           for(int i=0;i<r*(it?5:2);i++){
              int f=trial(seeds[i],2,b,q);
              if(f)return f;
           }
           if(w>H/18)continue;
           for(int i=0;i<r*4+15;i++){
              int f=trial(seeds[i],3,b,q);
              if(f)return f;
           }
           if(w>H/43)continue;
           for(int i=0;i<r*4+(it?40:20);i++){
              int f=trial(seeds[i],4,b,q);
              if(f)return f;
           }
           if(w>H/96)continue;
           for(int i=0;i<r*2+8;i++){
              int f=trial(seeds[i],5,b,q);
              if(f)return f;
           }
       }
       if(w<=H/126){int f=space(b,q,w);if(f)return f;}
       if(w<=H/1200){
           for(int i=0;i<(w<=H/1300?2000:400);i++){
              int f=trial(seeds[8*r+i],5,b,q);if(f)return f;
           }
           for(int d=6;d<=(w<H/5000?8:6);d++)for(int i=0;i<100;i++){
              int f=trial(seeds[i],d,b,q);if(f)return f;
           }
       }
       return 0;
    }
    void show(const Box& b,int dep,I w){
       fprintf(stderr,"%lld depth %d w%lld made %lld thin %lld at %.7lf %.7lf %.7lf %.7lf s %.2lf\n",
       (long long)leaves,dep,(long long)w,(long long)made,(long long)thin,double(b.m[0])/H,double(b.m[1])/H,
       double(b.m[2])/H,double(b.m[3])/H,double(clock())/CLOCKS_PER_SEC);
    }
    void visit(Box b,int dep){
       int r=0;
       for(int i=1;i<4;i++)if(b.d[i]*(1+(i==3))>b.d[r])r=i;
       I w=b.d[r]*(1+(r==3));
       if(leaves-shown>=50000){show(b,dep,w);shown=leaves;}
       if(3*abs(b.m[0])>2*H+3*b.d[0]){leaves++;return;}
       if(knownBox(b)||explore(b,w)==2){leaves++;return;}
       if(b.d[r]%2||w<=32){
           show(b,dep,w);
           throw logic_error("unresolved box");
       }
       b.d[r]/=2;
       b.m[r]-=b.d[r]; visit(b,dep+1);
       b.m[r]+=2*b.d[r]; visit(b,dep+1);
    }
    void run(int k,int m){
       must(k>=0&&k<m&&m<=H/2&&H%(2*m)==0);
       if(n==19 && m==16 && (k==1||k==2))limit=MAXD;
       visit({{0,0,0,(2*k+1)*H/(2*m)},{H,3*H,2*H,H/(2*m)}},0);
       printf("n=%d v=%d/%d boxes %lld  certificates %lld  cpu %.2f\n",n,k,m,(long long)leaves,(long long)made,double(clock())/CLOCKS_PER_SEC);
       for(int j=1;j<=MAXD;j++)if(attempt[j])printf(" %d:%lld/%lld",j,(long long)hits[j],(long long)attempt[j]);
       puts("");fflush(stdout);
    }
};
int main(int argc,char**argv){
  must(argc>=2&&argc<=5);
  int n=atoi(argv[1]),m=argc>2?atoi(argv[2]):16,k=argc>3?atoi(argv[3]):0,t=argc>4?atoi(argv[4]):(argc>3?k+1:m);
  must(n>=5&&n<=50&&0<=k&&k<t&&t<=m&&m<=H/2);
  for(int i=k;i<t;i++) Cover(n).run(i,m);
}

