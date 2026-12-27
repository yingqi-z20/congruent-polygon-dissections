#pragma once
#include "gap.hpp"
#include "test.hpp"
// c 的外包区间，以 1/Z0 为单位，不使用浮点三角函数。
constexpr I Z0=4096;
struct Center{
    I l=0,r=Z0;
    bool possible()const{return l<=r;}
    bool overlaps(Center p)const{return l<=p.r&&r>=p.l;}
    void meet(Center p){l=max(l,p.l);r=min(r,p.r);}
    static Center linear(I v,I d){
        Center s;
        if(v>0)s.l=d<=0?Z0+1:min(Z0+1,v*Z0/d);
        if(v>d)s.r=d>=0?-1:max(I(-1),Z0-(v-d)*Z0/(-d));
        return s;
    }
    static Center row(Arc a,int j){
        Center s;
        if(a.width()>=N/2)return s;
        for(int k=0;k<11;k++){
            I w=k*F+F/2;
            auto at=[&](I t){
                return linear(co(w-t+j*F)-H()-12,co(w-t)-co(w));
            };
            Center l=at(a.l),r=at(a.r);
            s.meet({min(l.l,r.l),max(l.r,r.r)});
        }
        return s;
    }
    void global(I G,int m,int d){
        I k=(G+1)/2;
        if(m)meet(linear(-sn(k-m*F)-10,-sn(k)));
        // |w| >= S 对两端的至少一个，与最大空隙界合用。
        I S=sn(d*(F/2)),C=co(k);
        for(I u:{0,1,2,3,4,5,6,7,8}){
            // S² + c² + 2 c S C <= 1，其中 c² >= u c/4-u²/64
            meet(linear(S*S/U-U-U*u*u/64-32,-u*U/4-2*S*C/U));
        }
    }
};
struct Limits{
    Center c;
    vector<vector<Center>> req;
    void prepare(Gap&g,int j){
        if(int(req.size())<=j)req.resize(j+1);
        auto&r=req[j];r.resize(g.n/2);
        for(int i=0;i<g.n/2;i++)r[i]=Center::row(g.range[i],j);
    }
    bool test(Gap&g,int j,Center d){
        auto&r=req[j];
        return g.run([&](int u){
           if(!g.allow(u))return false;
           Center s=d;
           for(int i:g.cols[u])s.meet(r[i/2]);
           return s.possible();
        });
    }
    bool refine(Gap&g,const vector<int>&A,I G,int m,int d){
       c={};c.global(G,m,d);
       if(!c.possible())return false;
       g.maxsteps=350;
       for(int j:A){
          prepare(g,j);
          if(j)g.mark((2*j+1)*F,0);
          else g.mark(F,F);
          if(!test(g,j,c))return false;
          I a=c.l,b=c.r;
          while(b-a>=Z0/64){
             I mid=(a+b)/2;
             if(test(g,j,{a,mid}))b=mid;
             else a=mid+1;
          }
          c.l=a;
          if(!j)continue;
          b=c.r;
          while(b-a>=Z0/64){
             I mid=(a+b+1)/2;
             if(test(g,j,{mid,b}))a=mid;
             else b=mid-1;
          }
          c.r=b;
       }
       return true;
    }
};
