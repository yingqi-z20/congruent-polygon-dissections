// Angles are measured in units of 40 degrees. All coordinates have scale H.
#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <stdexcept>
namespace nine {
using I=int64_t;
using W=__int128_t;
constexpr I H=I(1)<<26;
inline void check(bool t){if(!t)throw std::logic_error("range check failed");}
inline I sq(I x){return x*x;}
inline I cosine(I j){
    j%=9*H;if(j<0)j+=9*H;
    if(j>9*H/2)j=9*H-j;
    if(j>9*H/4)return -cosine(9*H/2-j);
    constexpr I M=I(1)<<44;
    I x=I(W(3141592653589793LL)*j*M/(W(4500000000000000LL)*H));
    I y=I(W(x)*x/M),b=M,c=M;
    for(int i=1;i<=11;i++){
        b=I(W(b)*y/(W(M)*(2*i-1)*(2*i)));
        c+=i%2?-b:b;
    }
    return c/(M/H);
}
struct D {
    I x=0,y=0,w=0;
    D operator-()const{return {-x,-y,w};}
    D conj()const{return {x,-y,w};}
    D operator+(D a)const{return {x+a.x,y+a.y,w+a.w};}
    D operator-(D a)const{return *this+(-a);}
    I norm()const{
        check(std::abs(x)<=24*H&&std::abs(y)<=24*H);
        return sq(x)+sq(y);
    }
    bool beyond(I r)const{return w<=8*H&&norm()>sq(r+w);}
    // rotation by an exact unit complex number enclosed in u
    D rot(D u)const{
        if(w>=8*H)return {0,0,64*H};
        check(std::abs(x)<=24*H&&std::abs(y)<=24*H&&u.w<=4*H);
        I t=(std::abs(x)+std::abs(y))*u.w/H+3;
        return {(x*u.x-y*u.y)/H,(x*u.y+y*u.x)/H,w+t};
    }
};
inline D unit(I a,I d=0){
    // absolute error for the unit vector <=4/H at centre
    return {cosine(a),cosine(9*H/4-a),4+(7*d+9)/10};
}
struct Polygon{
    std::array<D,9> N,V;
    I ap=cosine(H/2);
    Polygon(){
        for(int j=0;j<9;j++){N[j]=unit(j*H+H/2);V[j]=unit(j*H);}
    }
    // bit 0 allows outside, bit 1 allows inside
    int p(D z)const{
        if(z.w>=8*H)return 3;
        I r=z.norm();
        if(r>sq(H+z.w))return 1;
        if(z.w<ap-2&&r<sq(ap-2-z.w))return 2;
        I m=-2*H*H;
        for(D n:N)m=std::max(m,n.x*z.x+n.y*z.y);
        I t=m-H*ap,e=2*(std::abs(z.x)+std::abs(z.y))+H*(z.w+2);
        return t>e?1:t<-e?2:3;
    }
    D edge(int j,int k,int div)const{
        D a=V[j],b=V[(j+1)%9];
        check(0<=k&&k<=div);
        return {a.x+(b.x-a.x)*k/div,a.y+(b.y-a.y)*k/div,6};
    }
};
}
