#pragma once
#include "center.hpp"
// 沿空隙剪开时，每个模 D 的剩余类必须有占用。
// 在任一长为 g 的区间内可选择一个格点，并检查它的所有可能提升。
struct Density {
    int m;
    I span,g;
    Arc a,b,z;
    Density(const Region&V,int j):m(j),span((10-2*j)*F),
       g((V.bounds(-1,1).r+5)/6),a(V.bounds(1,0)),b(V.bounds(0,1)),z(V.bounds(1,1)){
        g=min(g,a.r);
        z.l=max(z.l,F);b.l=max(b.l,F);
    }
    bool use()const{return m&&b.r<(2*m+1)*F;}
    Center row(Arc s)const{
        if(s.r< -span||s.l>0)return {1,0};
        return Center::row({max(s.l,-span),min(I(0),s.r)},m);
    }
    Center cap(Arc s,Center fixed)const{
        auto join=[](Center x,Center y)->Center{
             if(!x.possible())return y;
             if(!y.possible())return x;
             return {min(x.l,y.l),max(x.r,y.r)};
        };
        fixed.meet(row(s));if(!fixed.possible())return fixed;
        Center sa=row(s-a),sb=row(s+b),ta=row(s+a),tb=row(s-b);
        Center sd=row(s-z),td=row(s+z);
        auto combine=[&](Center x,Center y){x.meet(y);x.meet(fixed);return x;};
        fixed.meet(join(join(combine(sa,sd),combine(sb,td)),combine(sa,sb)));
        if(!fixed.possible())return fixed;
        fixed.meet(join(join(combine(ta,td),combine(tb,sd)),combine(ta,tb)));
        return fixed;
    }
    bool restrict(Center& c)const{
        if(!use())return true;
        for(int k:{8,4,12,2,6,10,14,1,3,5,7,9,11,13,15}){
            I r=(z.l-g)*k/16;
            Center join{Z0+2,-1};
            for(Arc s{-r-g,-r};s.r>=-span;s=s-z){
               auto y=cap(s,c);if(!y.possible())continue;
               join.l=min(y.l,join.l);join.r=max(y.r,join.r);
            }
            c.meet(join);if(!c.possible())return false;
        }
        return true;
    }
};
