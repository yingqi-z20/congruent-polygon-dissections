#pragma once
#include "place.hpp"
#include "center.hpp"
#include "line.hpp"
#include "masks.hpp"
#include "strip.hpp"
struct Context{
    int m,d;
    vector<int> A,B;
    vector<Pattern> P;
    Context(int m,int d):m(m),d(d){
        P=patterns(m,d);
        ck(0<=m&&m<=3&&4-m<=d&&d<=4);
        for(int j=0;j<=m;j++)if(j==m||j<5-d)A.push_back(j);
        for(int j=-d;j<=d;j+=2)if(abs(j)==d||d==4-m||(m==1&&d==4&&!j))B.push_back(j);
    }
    bool normals(const Region&v,Arc t)const{
        // 对完整顶点，从零角的两行取出强制列。开区间端点亦由不共振排除。
        Arc a=v.bounds(1,0),b=v.bounds(0,1);
        for(int i:A)for(int j:B){
            Arc h=t+j*(F/2);
            if(!i&&a.r<=F&&(h-b).forbidden(F))return false;
            if(i&&a.r<=2*i*F&&b.r<=2*i*F){
                if((h-b+(-i*F)).forbidden(F)||(h+a+i*F).forbidden(F))return false;
            }
        }
        for(auto &q:P)if(q.permits(a,b,t,v.bounds(1,1)))return true;
        return false;
    }
};
struct Joint{
    Strip strip;
    using Key=array<int,4>;
    Key current{};
    vector<unique_ptr<Atom>> store;
    vector<Atom*> Q;
    vector<pair<Atom*,int>> roots;
    I calls=0,work=0,clips=0,cap=128;
    int steps=1000;
    bool hit=false;
    int R;
    Limits L;
    double witness[3]{};
    void start(int r,Gap &g){
        R=r;auto [a,b,h]=g.fold;
        Key k{R,a,b,h};if(current!=k){store.clear();current=k;}
        Q.clear();roots.clear();hit=false;calls=work=clips=0;
    }
    Atom& fresh(Gap&g){
        if(Q.size()==store.size())store.push_back(make_unique<Atom>(R,g.fold));
        Q.push_back(store[Q.size()].get());
        return *Q.back();
    }
    // 同一反射列在两个不同的 X 顶点上可能相斥。
    int used=0;
    int duo(const vector<Atom*>&L,int&bad,int k){
        if(++used>steps)return 0;
        int best=4,i0=0,j0=-1;
        for(int j=0;j<int(L.size());j++){
            auto &a=*L[j];
            for(int l=a.size-1;l>=0;l--){
                int i=a.need[l];if(a.st[i]!=1)continue;
                if(a.deg[i]<best){best=a.deg[i];j0=j;i0=i;if(best==1)break;}
            }
            if(best==1)break;
        }
        if(j0<0)return 1;
        auto &a=*L[j0];array<size_t,6>len;
        ck(L.size()<=len.size()&&k<2000);
        for(int j=0;j<int(L.size());j++)len[j]=L[j]->log.size();
        for(int u:a.rows[i0])if(!a.off[u]){
           bool ok=a.occupy(u);
           if(ok&&u%2){
              Arc h=a.t+a.t+a.g->range[u/2]+a.j*(F/2);
              for(auto b:L)if(b!=&a&&(h+b->j*(F/2)).forbidden(F)&&!b->forbid(u)){
                 ok=false;bad++;break;
              }
           }
           if(ok){
              int ans=duo(L,bad,k+1);
              if(ans!= -1)return ans;
           }
           for(int j=0;j<int(L.size());j++)L[j]->back(len[j]);
        }
        return -1;
    }
    bool possible(){
        vector<Atom*>L;
        array<size_t,6> len;
        for(auto a:Q)if(a->X){ck(L.size()<6);len[L.size()]=a->log.size();L.push_back(a);}
        used=0;int bad=0;
        int ans=duo(L,bad,0);
        for(int j=0;j<int(L.size());j++)L[j]->back(len[j]);
        return ans!=-1;
    }
    bool dfs(Poly& poly,int depth){
        if(++calls>cap||depth>110){hit=true;return true;}
        double best=-1;
        Cut cut{};
        Atom* node=nullptr;int col=-1;
        for(auto ptr:Q){
            Atom& h=*ptr;
            for(;;){
                int r=h.solution(steps);work+=h.visits;
                if(r<0)return false;
                if(!r){
                    for(int u=0;u<h.cn;u++)if(!h.off[u])h.sol.push_back(u);
                }
                bool retry=false;
                for(int u:h.sol){
                    if(h.off[u])continue;
                    for(auto &z:h.tests(u)){
                        double s=0;
                        Cut p=z.rough();
                        int b=poly.state(p,s);
                        if(b==0&&z.h){
                           p=z.relax(poly);
                           b=poly.state(p,s);
                        }
                        if(b<0){
                            if(!h.forbid(u))return false;
                            retry=true;break;
                        }
                        if(!b&&s>best){
                            best=s;cut=p;node=&h;col=u;
                        }
                    }

                }
                if(!retry)break;
            }
        }
        if((depth<2||!node)&&!possible())return false;
        if(!node){
            fill(witness,witness+3,0);
            for(auto&v:poly.V){
               witness[0]+=double(v.x)/double(v.h);
               witness[1]+=double(v.y)/double(v.h);
               witness[2]+=double(v.z)/double(v.h);
            }
            for(auto &z:witness)z/=poly.V.size();
            return true;
        }
        vector<size_t>marks;
        for(auto h:Q)marks.push_back(h->log.size());
        Poly l=poly;clips++;
        if(l.clip(cut)&&dfs(l,depth+1))return true;
        for(size_t j=0;j<Q.size();j++)Q[j]->back(marks[j]);
        return node->forbid(col)&&poly.clip(-cut)&&dfs(poly,depth+1);
    }
    bool run(const Context&C,Gap&g,int r,Arc t,I G,const Region& V,bool rad=false){
        start(r,g);
        int d=C.d;
        Poly poly;
        if(!rad){
        if(!poly.clip({-U,0,0,-L.c.l*(U/Z0)})||!poly.clip({U,0,0,L.c.r*(U/Z0)}))return false;
        if(C.m&&G<N){
            if(!poly.clip({sn((G+1)/2),0,0,sn((G+1)/2-C.m*F)+6}))return false;
        }
        }
        for(int j:C.B){
            I a=j*(F/2);
            ck(G>0&&G<=N);
            if(rad){
                if(!poly.clip(Radial::cut(co((G+1)/2),-co(a),-sn(a))))return false;
            }else if(!circle(poly,G,a))return false;
            auto&h=fresh(g);h.rad=rad;
            if(!h.init(g,t,j,d,true,G)||!h.insert(0,poly,true))return false;
            if(C.d==4-C.m&&d>=3&&G<=N/2&&G<=(2+2*C.m+d-abs(j))*F){
               for(int i=1;i<h.cn;i+=2){
                   Arc a=t+t+g.range[i/2]+j*F;
                   if(a.forbidden(F)&&!h.forbid(i))return false;
               }
            }
            roots.emplace_back(&h,0);
        }
        for(int j:C.A){
            auto&h=fresh(g);h.rad=rad;
            if(!h.init(g,t,j,d,false,G))return false;
            for(int i=0;i<2;i++)if(h.st[i]==1&&h.deg[i]==1){
                int v=-1;
                for(int u:h.rows[i])if(!h.off[u])v=u;
                ck(v>=0);
                if(!h.occupy(v)||!h.insert(v,poly,true))return false;
                roots.emplace_back(&h,v);
            }
        }
        for(int k=0;k<2;k++)for(auto [h,u]:roots)if(!h->insert(u,poly))return false;
        if(!rad&&!full_line(poly,t,d,C.m,V))return false;
        if(!strip.apply(poly,t,d,rad,L.c))return false;
        reverse(Q.begin(),Q.end());
        return dfs(poly,0);
    }
};
