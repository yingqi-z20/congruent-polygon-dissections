#pragma once
#include "center.hpp"
struct Cone{
    I radius=0,shift=0;
    // 方向参数均以一周 11 为单位。避开平移方向的弧半宽和该方向相对 t 的容许偏移。
    void init(I G,int d,Center c){
        radius=0;
        if(G>N/2||!c.possible())return;
        I C=co(d*F/2)+2,f=max(I(0),co((G+1)/2)-2);
        I b=f*F/C;
        for(int j=0;j<12;j++){
            if(b>16*F)break;
            Z num=2*Z(f)*Z0*F*F+Z(c.l)*U*(F*F+b*b);
            Z den=2*Z(C)*(Z0*U+c.l*f)*F;
            b=I(num*U/den);
        }
        if(b<F)return;
        b=min(b,16*F);
        auto first_angle=[](I right,auto yes){
            I l=0,r=right;
            while(l<r){
                I m=(l+r)/2;
                if(yes(m))r=m;else l=m+1;
            }
            return l;
        };
        // cos(angle) <= [2-c(1+b²)]/[2b(1-c)]。
        I L=c.l;
        auto maybe=[&](I k){
            return 2*Z(b)*(Z0-L)*F*(co(k)-2) <= Z(U)*((2*Z0-L)*F*F-L*b*b);
        };
        I u=first_angle(N/2,maybe);
        if(u==0)return;
        radius=u-1;
        // |w| <= 1-c f，因而 sin(d*pi/11 + |psi|) <= 1-c f。
        shift=first_angle(N/4-d*F/2,[&](I k){
           return (sn(k+d*F/2)-2)*Z0 > U*Z0-L*f;
        });
    }
    vector<Arc> good;
    void candidates(Gap&g,const Limits&L){
        good.clear();if(radius<F)return;
        for(int j=0;j<44;j++){
            Arc h{F*j/4,F*(j+1)/4};
            if(g.run([&](int u){
                if(!g.allow(u))return false;
                for(int i:g.cols[u])if(!L.req[0][i/2].overlaps(L.c))return false;
                Arc s=g.range[u/2];
                return !((u%2?-s:s)-h).forbidden(radius);
            })){
                if(!good.empty()&&good.back().r==h.l)good.back().r=h.r;
                else good.push_back(h);
            }
        }
    }
    bool possible(Arc t)const{
        if(radius<F)return true;
        for(auto h:good){
            Arc a=t-h;
            if(a.width()+2*shift>=N||mod(a.r+shift,N)<=a.width()+2*shift)return true;
        }
        return false;
    }
};
