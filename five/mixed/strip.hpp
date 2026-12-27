#pragma once
#include "radial.hpp"
#include "center.hpp"
// 三连占用转移。下标 i 的第 k 个可能起点是 ia+kD。
// 从此处到下一列，只准 k 不变（加 a）或 k 减一（减 b）。
struct Strip{
   struct Site{
      int k;
      Arc s[3];
      Center c;
      bool active=false;
   };
   struct Edge{
      int u,v;
      Arc plus,minus;
      vector<Test> tests;
      bool yes=false;
   };
   using Row=vector<Site>;
   using Arrows=vector<Edge>;
   vector<Row> rows;
   vector<Arrows> edges;
   int m=0;
   bool ready=false;
   template<class Fn>bool paths(Center c,Fn check){
       if(!ready)return true;
       for(auto&q:rows.front())q.active=q.c.overlaps(c);
       for(int i=0;i<int(edges.size());i++){
           for(auto&q:rows[i+1])q.active=false;
           bool any=false;
           for(auto&e:edges[i]){
              e.yes=rows[i][e.u].active&&rows[i+1][e.v].c.overlaps(c)&&check(e);
              if(e.yes)rows[i+1][e.v].active=any=true;
           }
           if(!any)return false;
       }
       for(int i=int(edges.size())-1;i>=0;i--){
          for(auto&q:rows[i])q.active=false;
          for(auto&e:edges[i]){
             e.yes=e.yes&&rows[i+1][e.v].active;
             if(e.yes)rows[i][e.u].active=true;
          }
       }
       return true;
   }
   bool angular(const Region&V,int j,Center&c,int n){
       m=j;I span=(10-2*m)*F;
       ready=m&&V.bounds(0,1).r<(2*m+1)*F&&V.bounds(1,1).l*5>span;
       if(!ready)return true;
       rows.clear();edges.clear();
       for(int i=-n;i<=n;i++){
          Row r;
          for(int k=-n;k<=n;k++){
             if(!i&&k)continue;
             Site q{};q.k=k;
             Arc z=V.bounds(i+k,k);
             if(z.r<0||z.l+2*V.bounds(1,1).l>span)continue;
             q.c=c;
             for(int l=0;l<3;l++){
                Arc s=V.bounds(i+k+l,k+l);
                s.l=max(s.l,I(0));s.r=min(s.r,span);
                if(s.l>s.r){q.c={1,0};break;}
                q.s[l]=s;
                q.c.meet(Center::row(-s,m));
             }
             if(q.c.possible())r.push_back(q);
          }
          if(r.empty())return false;
          rows.push_back(r);
       }
       for(int i=0;i<2*n;i++){
           Arrows a;
           for(int j=0;j<int(rows[i].size());j++){
               auto &p=rows[i][j];
               for(int l=0;l<int(rows[i+1].size());l++){
                  auto &q=rows[i+1][l];
                  int step=p.k-q.k;
                  if((step==0||step==1)&&p.c.overlaps(q.c)){
                     a.push_back({j,l,-q.s[step?2:0],p.s[step?0:2],{}});
                  }
               }
           }
           if(a.empty())return false;
           edges.push_back(std::move(a));
       }
       for(int z=0;z<3;z++){
           if(!paths(c,[](Edge&){return true;}))return false;
           Center orig=c;
           for(auto &r:rows){
               Center s{Z0+1,-1};
               for(auto&q:r)if(q.active){
                  s.l=min(s.l,q.c.l);s.r=max(s.r,q.c.r);
               }
               c.meet(s);
               if(!c.possible())return false;
           }
           if(c.l==orig.l&&c.r==orig.r)break;
       }
       return true;
   }
   bool apply(Poly&D,Arc t,int d,bool rad,Center c){
       if(!ready)return true;
       for(auto&ar:edges)for(auto&e:ar){
           e.tests.clear();
           for(int h:{-1,1}){
               Arc angle=(h==1?e.minus:e.plus)-t;
               if(rad){
                  Radial::project(d,angle+(h*m*F),-co(m*F),0,0,[&](Test z){e.tests.push_back(z);});
                  continue;
               }
               if(angle.width()>3*F)continue;
               I mid=angle.mid(),w0=d%2?0:F/2;
               I u=delta(max(angle.r-mid,mid-angle.l));
               if(u>U)continue;
               for(int j=0;j<11;j++){
                  I w=w0+j*F,E=w-mid;
                  e.tests.push_back({{-co(E),co(w),sn(w),H()-co(E-h*m*F)},
                       {sn(E),0,0,sn(E-h*m*F)},u});
               }
           }
       }
       auto admissible=[&](Edge&e){
           double s=0;
           for(auto&z:e.tests){
              int b=D.state(z.rough(),s);
              if(b<0||(!b&&z.h&&D.state(z.relax(D),s)<0))return false;
           }
           return true;
       };
       for(int z=0;z<2;z++){
           if(!paths(c,admissible))return false;
           for(auto&ar:edges){
               Edge*p=nullptr;
               for(auto&e:ar)if(e.yes){
                   if(p){p=nullptr;break;}
                   p=&e;
               }
               if(p)for(auto&q:p->tests)if(!D.clip(q.relax(D)))return false;
           }
       }
       return true;
   }
};
