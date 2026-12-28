#pragma once
// Independent half-space checks for verify_chord11.cpp and five/mixed/poly.hpp.
// The caller's vertices merely propose triples of existing constraints.
// All conclusions use nonnegative integer multipliers on the inequalities.
#include <cstdint>
#include <cstdio>
#include <stdexcept>
namespace Farkas {
using Small=std::int64_t;
using Big=__int128_t;
inline void require(bool yes) {
    if(!yes) throw std::logic_error("independent halfspace certificate failed");
}
struct Row {
    Small x,y,z,v;
    void guard()const {
        constexpr Small a=Small(1)<<29,b=Small(1)<<34;
        require(-a<=x&&x<=a&&-a<=y&&y<=a&&-a<=z&&z<=a&&-b<=v&&v<=b);
    }
};
#ifdef CHECK_CHORD
inline Row row(Plane p){return {p.a,p.b,p.c,p.p};}
inline int active(const Vertex& p,int i){return i==0?p.i:i==1?p.j:p.k;}
#else
inline Row row(Cut p){return {p.x,p.y,p.z,p.v};}
inline int active(const Point& p,int i){return p.on[i];}
#endif

struct Counts {
    Small empty=0,ranges=0,strictLow=0,more=0,tried=0;
    ~Counts(){
        std::fprintf(stderr,"Farkas empty %lld ranges %lld strictLow %lld retry %lld tried %lld\n",
                     (long long)empty,(long long)ranges,(long long)strictLow,
                     (long long)more,(long long)tried);
    }
};
inline Counts counts;

struct Cross {
    Small x,y,z;
    Cross(const Row& a,const Row& b):
        x(a.y*b.z-b.y*a.z),y(a.z*b.x-b.z*a.x),z(a.x*b.y-b.x*a.y){}
    Big value(const Row& r)const{return Big(x)*r.x+Big(y)*r.y+Big(z)*r.z;}
};
// For a,b,c feasible inequalities, deduce p.x X+p.y Y+p.z Z >= p.v.
// With strict=true, prove > instead. In particular p cannot be added.
inline bool combination(Row a,Row b,Row c,Row p,bool strict) {
    ++counts.tried;
    a.guard();b.guard();c.guard();
    Cross bc(b,c),ca(c,a),ab(a,b);
    Big d=bc.value(a);
    if(!d) return false;
    int sign=d<0?-1:1;
    d*=sign;
    Big i=-sign*bc.value(p),j=-sign*ca.value(p),k=-sign*ab.value(p);
    if(i<0||j<0||k<0) return false;
    // Check the actual certificate, even if the proposal formula was wrong.
    require(d>0 && i*a.x+j*b.x+k*c.x+d*p.x==0
                && i*a.y+j*b.y+k*c.y+d*p.y==0
                && i*a.z+j*b.z+k*c.z+d*p.z==0);
    Big result=i*a.v+j*b.v+k*c.v+d*p.v;
    return strict?result<0:result<=0;
}
template<class Faces,class Points>
inline void prove(const Faces& fs,const Points& vs,Row p,bool strict,std::size_t first) {
    p.guard();
    auto test=[&](std::size_t j){
        const auto& v=vs.at(j);
        return combination(row(fs.at(active(v,0))),row(fs.at(active(v,1))),
                           row(fs.at(active(v,2))),p,strict);
    };
    if(test(first)) return;
    ++counts.more;
    for(std::size_t j=0;j<vs.size();j++) if(j!=first && test(j)) return;
    require(false);
}
template<class Faces,class Points,class PlaneType>
inline void empty(const Faces& fs,const Points& vs,PlaneType p) {
    prove(fs,vs,row(p),true,0);
    ++counts.empty;
}
#ifndef CHECK_CHORD
template<class Faces,class Points>
inline void bounds(const Faces& fs,const Points& vs,Cut p,Small lo,Small hi,
                   std::size_t l,std::size_t r) {
    require(lo<=hi);
    Small lower=lo/W-(lo%W<0);
    Small upper=hi/W+(hi%W>0);
    bool strict=lo>0 && lower==0;
    // If lo>0 the lower bound must prove strict exclusion. Also check both
    // endpoints after division, even for ranges used only in trial guidance.
    prove(fs,vs,{p.x,p.y,p.z,p.v+lower},strict,l);
    prove(fs,vs,{-p.x,-p.y,-p.z,-p.v-upper},false,r);
    require(lo/W-1<=lower && hi/W+1>=upper);
    if(lo>0) require(strict || lower>0);
    if(hi<=SLACK*W) require(upper<=SLACK);
    ++counts.ranges;
    if(lo>0) ++counts.strictLow;
}
#endif
} // namespace Farkas
