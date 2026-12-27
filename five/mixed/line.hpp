#pragma once
#include "test.hpp"
// 对完整 Y 顶点 p_{-m}，从单侧满空隙中的离散占用引出额外点。
inline bool full_line(Poly&D,Arc t,int d,int m,const Region&V){
    if(!m)return true;
    I span=(10-2*m)*F;
    auto a=V.bounds(1,0),b=V.bounds(0,1),sum=V.bounds(1,1);
    I g=(V.bounds(-1,1).r+5)/6;
    I e=max(I(0),span-3*sum.l);
    if(b.r>=(2*m+1)*F||e+g>=a.l)return true;
    I low=(e+g+1)/2;
    if(!D.clip({-sn((2*m+1)*(F/2)-low),0,0,-sn(F/2-low)+6}))return false;
    I w0=(d%2?0:F/2);
    // 取半径 a 之前、e 之后和中间的一些格点，距要求位置不超过 g。
    for(int k:{0,8,4,2,6,1,3,5,7}){
        I l=e+(a.l-g-e)*k/8;
        Arc p{l,l+g};
        if(!k&&g==0)continue;
        if(k==8){p.l=a.l-g;p.r=a.r;}
        for(int u:{1,-1}){
            Arc angle=u==1?b+p-t:-(a+p)-t;
            I z=angle.mid();
            I h=delta(max(angle.r-z,z-angle.l));
            if(h>U)continue;
            for(int j=0;j<11;j++){
               I w=w0+j*F,E=w-z;
               Test test{{-co(E),co(w),sn(w),H()-co(E-u*m*F)},
                        {sn(E),0,0,sn(E-u*m*F)},h};
               if(!D.clip(test.relax(D)))return false;
            }
        }
    }
    return true;
}
inline bool circle(Poly&D,I G,I angle){
    I c=co((G+1)/2),x=co(angle),y=sn(angle);
    I s=U-c*c/U;
    for(I k:{0,2,4,1,3,6,8}){
        if(!D.clip({c+s*k/8,-x,-y,s*k*k/128+40}))return false;
    }
    return true;
}
