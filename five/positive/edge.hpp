#pragma once
// An independent disjunctive test for coverage of an arbitrary point on the
// boundary. All rejections use integer inequalities. Guidance may be inexact.
#include "../mixed/joint.hpp"
#include "../mixed/density.hpp"
#include <sstream>
#include <string>
#include <iostream>
#include <iomanip>
#include <tuple>
#include "cases.hpp"
using Bands = vector<Arc>;
constexpr int DEN=64;
constexpr I STEP=F/DEN;
inline double steps(I x){return double(x)/F;}
struct Sample{
    int k=0; // from kth vertex in units of 1/DEN, or relative to the X chart
    I base=0,rem=0;
    bool X=false;
    // vertices of P and of P' differ by ell, a half-integer.
    Sample(int kk,bool xx,I ell):k(kk),X(xx){
        I j=divfloor(k,DEN);
        base=j*F-(X?ell:0);
        rem=k-j*DEN;
    }
    I mean(I a,I b)const{return (a*(DEN-rem)+b*rem)/DEN;}
    I fac(I w,int e)const{
        return rem?mean(co(w-e*base),co(w-e*(base+F))):co(w-e*base);
    }
};
inline bool eqcut(Cut a,Cut b){return a.x==b.x&&a.y==b.y&&a.z==b.z&&a.v==b.v;}
struct CenterPoint{
    I a=0,b=0,c=0;
    explicit CenterPoint(const Poly&p){
        ck(!p.V.empty()&&p.V.size()<100000);
        for(auto &v:p.V)a+=v.a,b+=v.b,c+=v.c;
        I n=p.V.size();a/=n;b/=n;c/=n;
    }
    I eval(Cut p)const{return p.x*a+p.y*b+p.z*c-p.v*W;}
};
// A failed query proves that one of the cuts in "why" has to hold, on D.
// An empty list therefore proves the domain infeasible.
struct Why{
    vector<Cut> v;
    void add(Cut p){
        for(auto z:v)if(eqcut(p,z))return;
        v.push_back(p);
    }
};
struct Search:Logic{
    Gap &g;
    Arc t;
    I w0,G;
    int d,flip;
    const Poly *dom=nullptr;
    const CenterPoint *ctr=nullptr;
    Why *why=nullptr;
    Sample src{0,false,0};
    bool vertex=false,full=false,force=false;
    int m=0;
    I margin=0;
    vector<int> memo,seen;
    int serial=0;
    I attempts=0;
    Search(int r,Gap&grid):Logic(r,grid.fold),g(grid),memo(cn+n/2),seen(cn+n/2){
       ck(grid.cn==cn&&grid.n==n&&grid.mid==mid);
    }
    // Basic halfplanes of the target polygon, for an arbitrary source point.
    template<class Predicate>bool planes(Arc a,int e,bool toX,Predicate pass)const{
        if(a.width()>=3*F)return true;
        I z=a.mid(),h=delta(max(a.r-z,z-a.l));
        if(h>U)return true;
        for(int l=0;l<11;l++){
            I w=l*F+(toX?w0:F/2),E=w-z;
            I K=src.fac(E,e);
            Cut p{toX?0:co(w),toX?co(w):0,toX?sn(w):0,H()-K};
            if(src.X){p.y-=co(E);p.z-=e*sn(E);}
            else p.x-=co(E);
            if(!force&&ctr->eval(p)<=margin+W*32)continue;
            Cut k{0,0,0,src.fac(E-N/4,e)};
            if(src.X){k.y=sn(E);k.z=-e*co(E);} else k.x=sn(E);
            if(!pass(Test{p,k,h}))return false;
        }
        return true;
    }
    bool block(Test z){
        Cut a=z.rough();
        if(ctr->eval(a)>margin&&dom->range(a).first>0)return false;
        Cut b=z.relax(*dom);
        if(ctr->eval(b)<=margin)return true;
        if(dom->range(b).first<=0)why->add(b);
        return false;
    }
    bool allowed(int u){
        if(seen[u]==serial)return memo[u];
        seen[u]=serial;
        memo[u]=possible(u);
        return memo[u];
    }
    // Cancel the exact zero-order displacement on a supporting line.
    // For a Y source both the image and its conjugate must lie in P.
    bool chord(Arc s,bool reflect){
         I base=src.base;
         if(!reflect){
            I k=divfloor(s.l,N);
            if(s.r>(k+1)*N||(s.r==s.l&&!mod(s.l,N)))return true;
            s=s+(-k*N);
         }else if(src.X)s=s+t+t;
         for(int i:{-1,1}){
             if(src.rem && i<0)continue;
             I w=base+i*(F/2),e=1;
             Arc q;
             if(!reflect)q=(-s)+(2*w-N/2);
             else{
                 Arc z=s+2*w;I u=divfloor(z.l,N);
                 if(z.r>(u+1)*N||(!src.X&&z.r==z.l&&!mod(z.l,N)))continue;
                 e=u%2?1:-1;
                 q=(-s)+(N/2);
             }
             I E=q.mid()/2,h=delta((max(q.r-2*E,2*E-q.l)+1)/2);
             if(h>U)continue;
             Cut p{0,0,0,-e*src.fac(E,1)},k{0,0,0,e*src.fac(E-N/4,1)};
             if(src.X){p.y=-e*co(E);p.z=-e*sn(E);k.y=e*sn(E);k.z=-e*co(E);}
             else{p.x=-e*co(E);k.x=e*sn(E);}
             if(!block(Test{p,k,h}))return false;
         }
         return true;
    }
    bool possible(int u){
        if(src.X&&!chord(g.range[u/2],u%2))return false;
        if(!src.X)for(int i:cols[u])if(!chord(g.range[i/2],false)||!chord(g.range[i/2],true))return false;
        if(vertex&&!src.X&&!m&&d==4&&G<=4*F){
            Arc s=g.range[u/2];
            if(u&1)s=-s;
            if((s-t).forbidden(2*F))return false;
            for(int k:cols[u])if(k<2&&(s-t+(flip?2*F:-2*F)).forbidden(F))return false;
        }
        if(vertex&&src.X){
            if(u&1){
                if(full&&(t+t+g.range[u/2]+2*src.base).forbidden(F))return false;
            }else if((abs(src.base)==d*(F/2))&&G<=N/2&&d>=3){
                I z=2*d*F-N/2;Ray r;
                if(!g.permit(u/2,src.base<0?z:0,src.base<0?0:z,r))return false;
            }
        }
        for(int i:cols[u]){
            int k=i/2,id=cn+k;
            if(seen[id]!=serial){
                seen[id]=serial;
                Arc s=g.range[k];
                bool ok=true;
                if(vertex&&!src.X){
                    Ray r;
                    ok=g.permit(k,(2*m+1)*F,m?0:F,r);
                }
                if(ok&&(src.X||k!=0))ok=planes(src.X?s+t:s,1,false,[this](Test a){return block(a);});
                memo[id]=ok;
            }
            if(!memo[id])return false;
        }
        if(src.X&&!u)return true;
        int e=(u&1)?-1:1;
        Arc s=g.range[u/2];
        if(e<0)s=-s;
        if(!src.X)s=s-t;
        else if(e<0)s=s-t-t;
        return planes(s,e,true,[this](Test a){return block(a);});
    }
    bool dfs(int depth){
        if(++visits>maxsteps||depth>1000)return true;
        int best=4,x=-1;
        for(int j=size-1;j>=0;j--){
            int i=need[j];if(st[i]!=1)continue;
            if(deg[i]<best){best=deg[i];x=i;if(best==1)break;}
        }
        if(x<0)return true;
        auto pos=log.size();
        for(int u:rows[x])if(!off[u]&&allowed(u)){
            if(occupy(u)&&dfs(depth+1))return true;
            back(pos);
        }
        return false;
    }
    bool tryPoint(Sample s,bool isvertex=false,bool complete=false,int index=0){
        ck(serial<2000000000);serial++;
        ++attempts;src=s;vertex=isvertex;full=complete;m=index;
        force=false;
        fill(off.begin(),off.end(),0);
        fill(st.begin(),st.end(),0);fill(deg.begin(),deg.end(),3);
        st[0]=st[1]=1;need[0]=0;need[1]=1;size=2;visits=0;log.clear();
        if(s.X&&(!allowed(0)||!occupy(0)))return false;
        return dfs(0);
    }
    bool impose(Poly&p,Sample s,int u){
        src=s;force=true;
        auto add=[&](Test z){return p.clip(z.relax(p));};
        for(int i:cols[u]){
            Arc a=g.range[i/2];if(!s.X&&!i)continue;
            if(!planes(src.X?a+t:a,1,false,add))return false;
        }
        if(s.X&&!u)return true;
        Arc a=g.range[u/2];
        if(u&1)a=-a;
        if(!s.X)a=a-t;
        else if(u&1)a=a-t-t;
        return planes(a,u&1?-1:1,true,add);
    }
};
struct Cover{
   const Context &C;
   const Region&V;
   Search &h;
   I ell;
   int side;
   I used=0,cap=60;
   int budget=180;
   bool hit=false;
   double candidate[3]{};
   vector<int> seeds;
   int last=-1;
   Cover(const Context&c,const Region&v,Search&x):C(c),V(v),h(x){}
   void init(int flip,Arc t,I G,int res){
       side=flip;h.flip=flip;
       h.t=t;h.G=G;h.d=C.d;h.w0=C.d%2?0:F/2;
       ell=flip?6*F+C.d*(F/2):5*F-C.d*(F/2);
       h.maxsteps=budget;
       h.margin=SLACK*W;
       seeds.clear();
       for(int i:{11,1,3,9,5,7})seeds.push_back(i*DEN/2);
       for(int n=4;n<=res;n*=2)
         for(int i=1;i<11*n/2;i+=2)seeds.push_back(i*DEN/n);
   }
   // Need the assigned X vertices, and Y at 0 and possibly -1.
   bool setup(Poly&p,Center c){
       if(!p.clip({-U,0,0,-c.l*(U/Z0)})||!p.clip({U,0,0,c.r*(U/Z0)}))return false;
       for(int j:C.B){
           if(!circle(p,h.G,j*(F/2)))return false;
           if(!h.impose(p,{int(ell/STEP)+j*(DEN/2),true,ell},0))return false;
       }
       auto a=V.bounds(1,0),b=V.bounds(0,1);
       if(a.r<=F&&!h.impose(p,{0,false,ell},2*h.loc(0,-1)))return false;
       if(C.m&&b.r<=2*F){
           for(int i:{2*h.loc(-1,0),2*h.loc(0,1)+1})
             if(!h.impose(p,{-DEN,false,ell},i))return false;
       }
       if(!full_line(p,h.t,C.d,C.m,V))return false;
       return true;
   }
   bool proof(int key,Why &e){
       h.why=&e;e.v.clear();
       if(key<0){
           int i=-key-1;
           if(i<int(C.A.size())){
               int j=C.A[i];
               return !h.tryPoint({-j*DEN,false,ell},true,false,j);
           }
           int j=C.B[i-C.A.size()];
           int p=int(ell/STEP)+j*(DEN/2);
           // Full angle at a vertex outside Y. The bound using |j| is valid
           // for either of the two reflected placements of the chain.
           bool full=h.G<=N/2&&h.G<=(2+2*C.m+C.d-abs(j))*F;
           return !h.tryPoint({p,true,ell},true,full);
       }
       if(h.tryPoint({key,false,ell}))return false;
       if(h.tryPoint({key,true,ell}))return false;
       return key==11*DEN/2||!h.tryPoint({-key,true,ell});
   }
   bool branch(Poly&p,int depth){
       if(++used>cap||depth>95){hit=true;return true;}
       CenterPoint center(p);h.ctr=&center;h.dom=&p;
       Why e,best;
       int reason=-2;
       auto probe=[&](int key){
          if(!proof(key,e))return 0;
          if(e.v.empty())return -1;
          if(best.v.empty()||e.v.size()<best.v.size()){
              reason=key;best.v.swap(e.v);
          }
          return int(best.v.size()==1);
       };
       int done=0;
       if(last>=0)done=probe(last);
       for(int j=1;!done&&j<=int(C.A.size()+C.B.size());j++)done=probe(-j);
       for(int k:seeds)if(!done&&k!=last)done=probe(k);
       if(done<0)return false;
       if(best.v.empty()){
          candidate[0]=double(center.a)/W;candidate[1]=double(center.b)/W;candidate[2]=double(center.c)/W;
          return true;
       }
       if(reason>=0)last=reason;
       sort(best.v.begin(),best.v.end(),[&](Cut a,Cut b){return center.eval(a)>center.eval(b);});
       for(size_t j=0;j<best.v.size();j++){
          Cut z=best.v[j];
          if(j+1==best.v.size())return p.clip(z)&&branch(p,depth+1);
          Poly a=p;
          if(a.clip(z)&&branch(a,depth+1))return true;
          if(!p.clip(-z))return false;
       }
       ck(false);return true;
   }
   bool small(Arc t,I G)const{
       if(C.m||C.d!=4)return false;
       Arc a=V.bounds(1,0),b=V.bounds(0,1);
       auto close=[](Arc v,int k){
           return max(k*F-v.l,v.r-k*F)*Near::scale<=F;
       };
       for(auto q:Near::cases){
           if(!close(a,q.a)||!close(b,q.b)||!close(t,q.t))continue;
           if(q.b==4){
               if(a.r>F||!V.zero({5,7,-33}))continue;
           }else if(a.l<q.a*F)continue;
           if(b.l<q.b*F)continue;
           if(q.a+q.b>=4?G>4*F:q.a+q.b==2&&G>N/2)continue;
           return true;
       }
       return false;
   }
   I normalized=0;
   bool run(int side,Arc t,I G,int res,Center c){
       used=0;hit=false;
       init(side,t,G,res);
       Poly p;
       if(!setup(p,c))return false;
       if(small(t,G)){
         // |Re v|,|Im v| <= 1/8 is excluded by integer.cpp.
         ++normalized;
         for(auto u:vector<Cut>{{0,-U,0,0},{0,U,0,0},{0,0,U,0},{0,0,-U,0}}){
           u.v=-U/8;Poly k=p;
           if(k.clip(u)&&branch(k,0))return true;
         }
         return false;
       }
       return branch(p,0);
   }
};
