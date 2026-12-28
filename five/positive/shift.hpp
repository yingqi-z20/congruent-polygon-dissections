#pragma once
#include "../mixed/test.hpp"
// Exact angular tests for five consecutive vertices. See the shift proof.
// Constants are tested with the same certified cosine routine as the edge tests.
struct Shift {
    static void constants(){
        // At G<=4 the projections at the two X endpoints force every mark
        // with |s-t|<=2 to violate an X supporting line.
        I J=co(3*F/2),C=co(2*F),S=sn(2*F);
        ck((J-2)*(J-2)>U*(C+2)); // also stronger than J^2 > H^2 C
        // At G<=3 and c>=11/100, all radii in the sector |theta|<=1.5
        // are less than sin(4 pi/11); it is enough to check c=11/100.
        ck((S-2)*100>89*U);
        ck(Z(10000)*(S-2)*(S-2)>Z(10121)*U*U-Z(2200)*U*(co(F)-2));
        ck((S-2)*100>100*(H()+2)-11*(J-2));
        // At c<11/100, the p0 orbit cannot meet [11/8,13/8].
        ck(89*(co(F/8)-2)+11*(J-2)>100*(H()+2));
    }
    static bool skip(const Region&V,Arc t,I G,int side){
        if(G>4*F)return false;
        Arc a=V.bounds(1,0),b=V.bounds(0,1);
        if(a.r<F&&b.l>=6*F&&2*b.r-12*F+2*a.r<F){
            Arc s={F,2*b.r-N};
            if((s-t).forbidden(2*F))return true;
        }
        if(G>3*F)return false;
        // Neither -a nor b can be a direct mark. One of the end vertices
        // (with a complete corner) has normal t+2 on side 0, t-2 on side 1.
        auto ban=[&](Arc s){
            return (s-t).forbidden(2*F)||(s-t+(side?2*F:-2*F)).forbidden(F);
        };
        if(!ban(-a)||!ban(b))return false;
        if(a.l>=35*F/8&&b.r<=145*F/32&&V.bounds(-1,1).r<=F/32)return true;
        return a.l>=39*F/8&&b.r<=5*F&&t.l>=19*F/4&&t.r<=25*F/4;
    }
};
