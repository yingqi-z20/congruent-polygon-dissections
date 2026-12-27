#pragma once
#include "gap.hpp"
#include "radial.hpp"
// a=11x, b=11(1-y)。Y 类取 p_{-j}，X 类取以两端中点为基准、坐标角 g=j/2 的顶点。
struct Atom:Logic{
    int j=0,d=0;
    bool X=false,rad=false;
    Arc t;
    Gap* g=nullptr;
    vector<vector<Test>> con;
    Atom(int R,Fold f):Logic(R,f),con(cn){}
    bool init(Gap &grid,Arc tt,int jj,int dd,bool xx,I G){
        g=&grid;t=tt;j=jj;d=dd;X=xx;
        fill(off.begin(),off.end(),0);fill(deg.begin(),deg.end(),3);fill(st.begin(),st.end(),0);
        for(auto&v:con)v.clear();
        log.clear();st[0]=st[1]=1;need[0]=0;need[1]=1;size=2;
        if(!X){
           if(j)g->mark(F*(2*j+1),0);
           else g->mark(F,F);
           for(int i=0;i<cn;i++)if(!g->allow(i)&&!forbid(i))return false;
        }else{
           if(!occupy(0))return false;
           if(abs(j)==d&&d>=3&&G<=N/2){
              I bound=(2*d)*F-N/2;
              for(int i=2;i<cn;i+=2){
                 Ray cut;
                 if(!g->permit(i/2,j<0?bound:0,j<0?0:bound,cut)&&!forbid(i))return false;
              }
           }
        }
        return true;
    }
    template<class Op>void emit(int u,Op op){
        if(rad){Radial::emit(*g,t,j,d,X,u,op);return;}
        I w0=(d%2?0:F/2);
        auto put=[&](Arc a,int e,bool prime){
           // 非 prime 为 Y 中的像，prime 为 X 中的像；角依赖量为 E=w-a。
           if(a.width()>=3*F)return;
           I z=a.mid(),r=max(a.r-z,z-a.l),h=delta(r);
           if(h>U)return;
           I beta=X?-e*j*(F/2):e*j*F;
           for(int l=0;l<11;l++){
              I w=l*F+(prime?w0:F/2);
              I E=w-z,cs=co(E),ss=sn(E);
              I lim=H()-co(E+beta),drv=sn(E+beta);
              Cut p{prime?0:co(w),prime?co(w):0,prime?sn(w):0,lim};
              Cut k{0,0,0,drv};
              if(X){p.y-=cs;p.z-=e*ss;k.y=ss;k.z=-e*cs;}
              else{p.x-=cs;k.x=ss;}
              if(lim<p.m())op(Test{p,k,h});
           }
        };
        auto chord=[&](Arc s,bool reflect){
            I base=X?j*(F/2):-j*F;
            if(!reflect){
                I k=divfloor(s.l,N);
                if(s.r>(k+1)*N||(s.r==s.l&&!mod(s.l,N)))return;
                s=s+(-k*N);
            }else s=s+t+t;
            for(int i:{-1,1}){
                I w=base+i*(F/2),e=1;
                Arc q;
                if(!reflect)q=(-s)+(2*w-N/2);
                else{
                    Arc z=s+2*w;I u=divfloor(z.l,N);
                    if(z.r>(u+1)*N)continue;
                    e=u%2?1:-1;
                    q=(-s)+(N/2);
                }
                I E=q.mid()/2,h=delta((max(q.r-2*E,2*E-q.l)+1)/2);
                if(h>U)continue;
                Cut p{0,0,0,-e*co(E-base)},k{0,0,0,e*sn(E-base)};
                if(X){p.y=-e*co(E);p.z=-e*sn(E);k.y=e*sn(E);k.z=-e*co(E);}
                else{p.x=-co(E);k.x=sn(E);}
                op(Test{p,k,h});
            }
        };
        if(X)chord(g->range[u/2],u%2);
        else for(int i:cols[u])chord(g->range[i/2],false);
        for(int i:cols[u]){
            Arc s=g->range[i/2];
            if(!X&&!s.width()&&!mod(s.l,N))continue;
            put(X?s+t:s,1,false);
        }
        if(!X||u){
            int e=u%2?-1:1;
            Arc s=g->range[u/2];if(e<0)s=-s;
            if(!X)s=s-t;
            else if(e<0)s=s-t-t;
            put(s,e,true);
        }
    }
    const vector<Test>& tests(int u){
        auto&v=con[u];
        if(v.empty())emit(u,[&](Test a){v.push_back(a);});
        return v;
    }
    // 已知这一列必选。
    bool insert(int u,Poly&p,bool rough=false){
        for(auto z:tests(u))if(!p.clip(rough?z.rough():z.relax(p)))return false;
        return true;
    }
    int solution(int steps){
        auto k=log.size();visits=0;sol.clear();maxsteps=steps;
        bool r=search(0);back(k);
        return !r?-1:visits>steps?0:1;
    }
};
