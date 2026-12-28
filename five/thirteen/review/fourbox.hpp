#pragma once
#include "../../review/trig.hpp"

namespace {
I cosine(I t,I D) {
    t=abs(t%(2*D*H));
    t=std::min(t,2*D*H-t);
    struct Cached { I angle,den,value; };
    static Cached table[65536]{};
    auto& e=table[(t^(t>>12)^(t>>23))&65535];
    if(e.den==D&&e.angle==t)return e.value;
    auto sum=cos_interval(t,D);
    constexpr I Q=S/U;
    I m=std::clamp((sum.lo+sum.hi)/(2*Q),-U,U);
    ensure((m-2)*Q<sum.lo && sum.hi<(m+2)*Q,"cosine not enclosed");
    e={t,D,m};
    return m;
}

struct Box {
    array<I,4> lo,hi;
    I norm(int j) const {return std::max(abs(lo[j]),abs(hi[j]));}
};
struct Atom {
    int variable,phase,power;
    I weight;
};
struct Frame {
    int h,step;
    int D=26*h;  // 2*pi/13 is 4*h units, 2*pi*step/h is 52*step units
    int scale=h==3 ? 26 : D;
};
// A term is weight times exp(i*(phase*pi/D + power*theta)). Variable 0
// contributes a constant. Variables 1,2,3 have integer coordinates c,x,y.
vector<Atom> expand(Frame f,I px,I py,const vector<int>& path,int k,int vertex=-1) {
    vector<Atom> a{{1,f.D,0,1}};
    if (vertex<0) {
        a.push_back({0,0,0,px});
        a.push_back({0,f.D/2,0,py});
    } else {
        a.push_back({0,4*f.h*vertex,0,H});
    }
    for(int e:path) {
        int r=-52*f.step*(e%f.h);
        auto turn=[&](int s){for(auto& t:a) t.power+=s;};
        auto shift=[&](int s,int sign) {
            a.push_back({2,r,0,sign});
            a.push_back({3,r+f.D/2*s,0,sign});
        };
        // Apply the four maps to the parent expression in forward order.
        switch(e/f.h) {
            case 0: turn(1);shift(1,1);break;
            case 1: turn(-1);shift(-1,1);break;
            case 2: shift(1,-1);turn(-1);break;
            case 3: shift(-1,-1);turn(1);break;
        }
    }
    for(auto& t:a) t.phase+=52*f.step*k;
    a.push_back({1,0,0,1});
    return a;
}
struct Plane {
    array<I,4> f{},g{},second{};
    Plane(Frame frame,const vector<Atom>& a,I v,int ell,int sign) {
        f[0]=-H*sign*cosine(2*frame.h*H,frame.D);
        for(auto t:a) {
            I q=H*(t.phase-2*frame.h*(2*ell+1))+frame.scale*v*t.power;
            f[t.variable]+=sign*t.weight*cosine(q,frame.D);
            g[t.variable]+=sign*t.weight*t.power*cosine(q+frame.D*H/2,frame.D);
            second[t.variable]+=abs(t.weight)*t.power*t.power;
        }
    }
    // Minimize both affine Taylor bounds by choosing each endpoint separately.
    bool proves(const Box& box,I h) const {
        I rem=second[0];
        for(int j=0;j<3;++j) rem+=second[j+1]*box.norm(j);
        for(I s:{-h,h}) {
            W z=W(H)*f[0]+W(s)*g[0]-640*W(H)*H;
            for(int j=0;j<3;++j) {
                W coeff=W(H)*f[j+1]+W(s)*g[j+1];
                z+=coeff*(coeff<0?box.hi[j]:box.lo[j]);
            }
            if (2*H*z<=W(U)*rem*h*h) return false;
        }
        return true;
    }
};

}
