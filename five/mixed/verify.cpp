#include "joint.hpp"
#include "cone.hpp"
#include "density.hpp"
using Bands=vector<Arc>;
struct Verify:Bank{
   Context C;
   Joint J;
   I blocks=0,trials=0,lp=0,bd=0,open=0,uid=0,show=0;
   int R=5,filter=6;
   I limit=F/512;
   int level=0,extra=0;
   Verify(int m,int d):C(m,d){}
   double cpu(){return double(clock())/CLOCKS_PER_SEC;}
   Bank gates;
   Cone cone;
   Gap *Q0=nullptr;
   bool strict=false;
   bool first(Arc t,I G){
      if(!Q0)return true;
      auto&g=*Q0;
      I width=G<=3*F?2*F:0;
      if(strict)width=5*F/2;
      return g.run([&](int u){
         if(!g.allow(u))return false;
         for(int i:g.cols[u])if(!J.L.req[0][i/2].overlaps(J.L.c))return false;
         Arc s=g.range[u/2];
         if(u%2)s=-s;
         auto [x,y]=g.xy[u/2];
         if(u%2)x=-x,y=-y;
         bool mark=(x==0&&!y)||(!x&&y==-1)||(x==-1&&!y);
         I z=mark?(G<=2*F?3*F:2*F):width;
         if(z&&(s-t).forbidden(z))return false;
         return true;
      });
   }
   void init_first(const Region&V,I G){
      Q0=nullptr;
      cone.init(G,C.d,J.L.c);
      if((C.m||G>3*F)&&cone.radius<F)return;
      auto&g=gates.get(V,filter);
      g.set(V);g.maxsteps=500;
      strict=G<2*F||(G==2*F&&!g.trial(2*F,0));
      g.mark(F,F);
      cone.candidates(g,J.L);
      if(!C.m&&G<=3*F)Q0=&g;
   }
   void check_t(const Region&V,Arc t,I w,Gap &g,int r,I G,Bands&out){
       if(!cone.possible(t)||!C.normals(V,t))return;
       if(t.width()>max(F/2,w)&&t.width()>w){
            I c=t.mid();
            check_t(V,{t.l,c},w,g,r,G,out);check_t(V,{c,t.r},w,g,r,G,out);
            return;
       }
       if(!first(t,G))return;
       if(t.width()<=F/2){
          J.steps=w>F/32?140:w>F/128?480:1400;
          J.cap=w>F/32?6:w>F/128?18:80;
          trials++;
          if(G<=N/2&&C.d>=2){
              bool ok=J.run(C,g,r,t,G,V,true);
              lp+=J.calls;bd+=J.work;
              if(!ok)return;
          }
          bool pass=J.run(C,g,r,t,G,V);
          lp+=J.calls;bd+=J.work;
          if(!pass)return;
#ifdef DIAG
          if(t.width()<=w&&w<=F/32&&open<30)fprintf(stderr,"cell %.7f %.7f t %.7f w %.7f h%d c%.6f v%.6f %.6f cost %lld\n",double(V.bounds(1,0).mid())/F,double(V.bounds(0,1).mid())/F,double(t.mid())/F,double(w)/F,J.hit,J.witness[0],J.witness[1],J.witness[2],J.calls);
#endif
       }
       if(t.width()<=w){
          if(!out.empty()&&out.back().r==t.l)out.back().r=t.r;
          else out.push_back(t);
          return;
       }
       I c=t.mid();
       check_t(V,{t.l,c},w,g,r,G,out);check_t(V,{c,t.r},w,g,r,G,out);
   }
   I bound(const Region&V)const{
      I l=V.bounds(1,1).l;
      I prev=max(N/2,N-max(l,F)*23/8);
      I b=V.bounds(0,1).r;
      if(b>N/2)return prev;
      return min(prev,max(b,N-3*max(l,F)+(V.bounds(-1,1).r+5)/6));
   }
   void go(const Region&V,const Bands&T,int k){
       ck(k<440);level=max(level,k);
       if(++blocks%2000==0||trials>=uid+5000){
           uid=trials;
           fprintf(stderr,"blocks %lld trials %lld lp %lld open %lld at %.6f %.6f cpu %.2f\n",blocks,trials,lp,open,double(V.v[0].x)/V.v[0].h,double(V.v[0].y)/V.v[0].h,cpu());
       }
       I G=bound(V);
       I q=(2*C.m+1)*F;
       if(G<q)return;
       Arc a=V.bounds(1,0),b=V.bounds(0,1);
       if(b.r<=F||b.l>=10*F)return;
       I ws=max(a.width(),b.width());
       auto branch=[&](Ray cut,const Bands&bands){
           V.divide(cut,[&](const Region&p,int side){(void)side;go(p,bands,k+1);});
       };
       Ray offer;
       for(int r:{3,filter}){
          auto&g=get(V,r);g.set(V);
          g.maxsteps=r==3?140:950;
          for(int j=0;j<=int(C.m!=0);j++){
             if(!g.trial(j?q:F,j?0:F))return;
             int h=g.suggestion();
             if(h>=0&&!offer)offer=g.cuts[h];
          }
          if(r==3&&ws>=F/3&&offer){branch(offer,T);return;}
       }
       if(offer&&ws>F/7){branch(offer,T);return;}
       auto bisect=[&](){
           I at=(a.width()>=b.width()?a:b).mid();
           return a.width()>=b.width()?Ray{F,0,-at}:Ray{0,F,-at};
       };
       if(ws>F/5){branch(bisect(),T);return;}
       if(G>q){
          auto&g=get(V,filter);
          g.maxsteps=500;
          for(I w:{5*F,4*F,3*F,5*F/2,2*F,3*F/2}){
             if(w>=G||w<=q)continue;
             if(!g.trial(w,0))G=w;
             else break;
          }
       }
       if(!J.L.refine(get(V,filter),C.A,G,C.m,C.d))return;
       for(int j:C.A)if(j&&!Density(V,j).restrict(J.L.c))return;
       if(!J.strip.angular(V,C.m,J.L.c,8))return;
       int r=ws>=F/16?2:ws>=F/64?min(3,R):ws>=F/160?min(4,R):R;
       auto&g=get(V,r);g.set(V);
       init_first(V,G);
       Bands out;
       for(auto t:T)check_t(V,t,max(2*ws,limit),g,r,G,out);
       if(out.empty())return;
       if(offer&&ws>limit){branch(offer,out);return;}
       if(ws>limit){branch(bisect(),out);return;}
       open++;
       printf("open %d %lld",V.dim(),G);
       for(auto [x,y,h]:V.v)printf(" %lld %lld %lld",x,y,h);
       printf(" T");for(auto [l,h]:out)printf(" %lld %lld",l,h);
       puts("");fflush(stdout);
   }
};
int main(int argc,char**argv){
   ck(argc>=3);
   int m=atoi(argv[1]),d=atoi(argv[2]);
   Verify v(m,d);
   if(argc>3){I n=atoi(argv[3]);ck(n>0&&n<=F/4);v.limit=F/n;}
   if(argc>4)v.R=atoi(argv[4]);
   if(argc>5)v.filter=atoi(argv[5]);
   v.go(Region::start(),{{0,N}},0);
   printf("m=%d d=%d blocks %lld trials %lld lc %lld dfs %lld open %lld depth %d cpu %.2f\n",m,d,v.blocks,v.trials,v.lp,v.bd,v.open,v.level,v.cpu());
   return v.open?1:0;
}
