#include "gate.hpp"
#include "tree.hpp"
#include <unordered_map>
#include "mesh.hpp"
#define ISMESH
#ifdef OFFSET_BANK
#include "bank.hpp"
#endif
struct Solver{
 int n,beta;
 Gate g;
 Tree tree;
 deque<Cert> recent;
 unordered_map<I,Tab> tbl;
 I leaves=0,open=0,hit=0,first=0,dual=0;
 I limit=H/24000;
 I visits[12]{},ok[12]{};
#ifdef OFFSET_BANK
 Bank bank;
#endif
 deque<pair<Seed,int>> good;
 Solver(int n,int beta):n(n),beta(beta),g(n,beta),tree(g){}
 const Tab& table(I a){
     if(tbl.size()>1200)tbl.clear();
     return tbl.try_emplace(a,n,a).first->second;
 }
 int add(Cert z,const Box& b,const Box& probe,int kind){
     if(!z.covers(probe))return 0;
     bool pass=z.covers(b);
     recent.push_front(std::move(z));
     if(recent.size()>60)recent.pop_back();
     hit++;active=leaves;ok[kind]++;return pass?2:1;
 }
 I renew=0,active=0;
 int search(const Box& b,const Box& probe,I w,bool renewOnly=false){
   g.set(b);tree.setup();
   double m=double(w)/H;
   if(!beta&&w<=H/8){
      double j=6*g.c+2*g.e+4*real(g.v*g.b);
      if(abs(j)>5*(1-real(g.v))){
         Cert z;z.a=b.m[4];
         z.q.emplace_back(table(z.a),j>0?1:-1);
#ifdef OFFSET_LOCAL
         // Keep the analytic inequality separate from depth-one mesh tests.
         static_assert(DEG<10);
         visits[10]++;
         int r=add(std::move(z),b,probe,10);
#else
         int r=add(std::move(z),b,probe,1);
#endif
         if(r)return r;
      }
   }
   if(!renewOnly&&w<=H/110){
      for(auto h:good){
         Seed seed=h.first;int d=h.second;
         visits[d]++;
         if(!tree.trySeed(seed,d,min(.08,m*2.2)))continue;
         int r=add(tree.check(table(b.m[4]),seed,tree.obs),b,probe,d);
         if(r)return r;
      }
   }
   int last=w>H/6?0:(w>H/22?1:(w>H/65?2:(w>H/200?3:w>H/430?4:w>H/1200?5:w>H/2300?6:w>H/3200?7:8)));
   if(renewOnly)last=min(last,3);
   for(int it=0;it<=last;it++){
      // 先试有较大余量的必要条件
      double eps=max(.000008,min(.18,m*(it==0?1.4:it==1?1.1:it==2?1.9:it==3?.60:1.35)));
      int f=it==0?1:it==1?2:it==2?8:it==3?4:it==4?16:0;
      int d=min(4,it+1);
      for(int i=0;i<f;i++)for(int j=0;j<=n/2;j++){
         Seed h={j,H*i/f};visits[0]++;
         if(!g.trySeed(h,d,eps))continue;
         int r=add(Check(table(b.m[4]),beta,g.note).get(h),b,probe,0);
         if(r)return r;
      }
      if(it==0)continue;
      d=it<=2?2:it<=6?3:4;
      f=it==1?2:it==2?4:it==3?3:it==4?8:it==5?16:it==6?40:it==7?4:16;
      double e2=min(.24,m*(it==1?1.1:it==2?.50:it==3?1.5:it==4?1.:it==5?2.4:it==6?2.:it==7?3.:1.5));
      for(int i=0;i<f;i++)for(int j=0;j<=n/2;j++){
         Seed h={j,(H-64)*i/f,H-64};
         if(it==6){
            I rad[]={7*H/8,15*H/16,3*H/4,31*H/32,H/2};
            h.len=rad[i%5];h.frac=h.len*(i/5)/8;
         }
         visits[d]++;
         if(!tree.trySeed(h,d,e2))continue;
         int r=add(tree.check(table(b.m[4]),h,tree.obs),b,probe,d);
         if(r){
            if(it>=4){
               good.push_front({h,d});
               if(good.size()>5)good.pop_back();
            }
            return r;
         }
      }
   }
   if(!renewOnly&&w<H/1370)return spatial(b,probe,w,false);
   return 0;
 }
 int spatial(const Box& b,const Box& probe,I w,bool fast){
   int cap=fast?(w>H/1200?48:96):w>H/2500?48:w>H/5000?80:w>H/8000?120:w>H/15000?200:352;
   for(int N:{32,48,64,80,96,120,160,200,256,352}){
      if(N>cap)break;
      Mesh u(tree);
      I high=0;Cert best;int level=0,cnt=0;
      const Tab& tab=table(b.m[4]);
      u.go(N,DEG,.85/N,320,[&](Seed seed,int dep){
          visits[dep]++;
          Cert q=tree.check(tab,seed,tree.obs);
          if(!q.covers(probe))return false;
          ++cnt;
          I lo=1,hi=H/8;
          while(lo+1<hi){
             I x=(lo+hi)/2;
             Box m=b;for(int i=0;i<5;i++)m.r[i]=(i==4?x/4:x);
             if(q.covers(m))lo=x;else hi=x;
          }
          if(lo>high){high=lo;best=std::move(q);level=dep;}
          return high>max(8*w,H/150)||cnt>=24;
      });
      if(high)return add(std::move(best),b,probe,level);
   }
   return 0;
 }
#ifdef OFFSET_BOOST
#include "boost.hpp"
#endif
    bool divide(Box const& b){
        Few cand[6];int m=0;
        for(int j=0;j<min(12,int(recent.size()));j++)if(recent[j].residual(b,cand[m])){
            if(cand[m].cnt==0)return true;
            for(int k=0;k<m;k++)if(cand[m].impossible(cand[k]))return true;
            m++;if(m==6)break;
        }
        return false;
    }
 bool recentFits(const Box& b){
    for(int j=0;j<int(recent.size());j++)if(recent[j].covers(b)){
       if(j)swap(recent[j],recent[0]);
       return true;
    }
    return false;
 }
 void show(const Box& b,I w){
    fprintf(stderr,"leaves %lld made %lld unresolved %lld w %lld at %f %f %f %f %f cpu %.3f\n",
     (long long)leaves,(long long)hit,(long long)open,(long long)w,b.at(0),b.at(1),b.at(2),b.at(3),b.at(4),double(clock())/CLOCKS_PER_SEC);
 }
 void go(Box b){
   if(abs(b.m[0])+abs(b.m[3])>5*H/4+b.r[0]+b.r[3]){leaves++;return;}
   int h=max_element(b.r.begin(),b.r.begin()+4)-b.r.begin();
   if(4*b.r[4]>b.r[h])h=4;
   I w=b.r[h]*(h==4?4:1);
   if(leaves-first>=500000)show(b,w),first=leaves;
   if(recentFits(b)){leaves++;return;}
#ifdef OFFSET_BANK
   if(w<=H/160
#ifdef OFFSET_LOCAL
      &&abs(b.m[2])<H/30
#endif
#ifdef OFFSET_FOCUS
      // A proposal filter only. Failure skips the bank, never the box.
      &&abs(b.m[0])<H/25&&abs(b.m[3])<H/25
      &&abs(b.m[0]+2*b.m[1])<H/80&&abs(7*b.m[0]-8*b.m[2])<H/20
#endif
   ){
      ++visits[11];
      if(bank.covers(b)){++ok[11];++hit;++leaves;return;}
   }
#endif
   if(w<=H/8&&divide(b)){leaves++;dual++;return;}
#ifdef OFFSET_BOOST
   if(w<H/1200 && leaves>=boostAt && goDeeper(b,w,false)){leaves++;return;}
#endif
   Box probe=b;
   if(w>limit)for(I&r:probe.r)r/=w>=H/90?6:4;
   if(!recentFits(probe)){
      int s=search(b,probe,w);
      renew=leaves;
      if(s==2){leaves++;return;}
   }else if(w<H/90&&leaves-renew>=32){
      renew=leaves;
      if(search(b,b,w,true)==2){leaves++;return;}
      if(leaves-active>=1600){
         active=leaves;
         if(spatial(b,b,w,true)==2){leaves++;return;}
      }
   }
   if(w<=limit||b.r[h]%2){
#ifdef OFFSET_BOOST
      if(goDeeper(b,w,true)){leaves++;return;}
#endif
      if(open<4||open%50000==0)show(b,w);
      open++;leaves++;return;
   }
   b.r[h]/=2;
   b.m[h]-=b.r[h];go(b);
   b.m[h]+=2*b.r[h];go(b);
 }
 void run(int k,int m){
   ck(0<=k&&k<m&&m<=H/2&&H%(2*m)==0);
   go({{0,0,0,0,(2*k+1)*H/(2*m)},{5*H/4,9*H/4,9*H/4,5*H/4,H/(2*m)}});
   printf("n=%d beta=%d a=%d/%d leaves=%lld made=%lld unresolved=%lld cpu %.3f\n",
    n,beta,k,m,(long long)leaves,(long long)hit,(long long)open,double(clock())/CLOCKS_PER_SEC);
   printf("dual %lld ",(long long)dual);for(int i=0;i<12;i++)if(visits[i])printf("%d:%lld/%lld ",i,(long long)ok[i],(long long)visits[i]);puts("");fflush(stdout);
 }
};
int main(int argc,char**argv){
#ifdef OFFSET_BANK
 ck(argc==8);
#else
 ck(argc==6||argc==7);
#endif
 int n=atoi(argv[1]),b=atoi(argv[2]),m=atoi(argv[3]),k=atoi(argv[4]),t=atoi(argv[5]);
 bool pass=true;ck(k>=0&&t<=m&&t>k);
 for(int j=k;j<t;j++){
    Solver s(n,b);if(argc>6){int d=atoi(argv[6]);ck(d>0);s.limit=H/d;}
#ifdef OFFSET_BANK
    s.bank.read(argv[7],n,b,s.tree,j,m);
#endif
    s.run(j,m);if(s.open)pass=false;
 }
 return pass?0:1;
}
