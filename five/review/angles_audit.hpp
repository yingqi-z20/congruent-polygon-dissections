#pragma once
// Runtime observations of rational angle cells and negative-center LP witnesses.
// Works with both sign conventions. All identities are evaluated on integers.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <numeric>
#include <stdexcept>
#include <vector>

namespace AngleAudit {
using T=std::int64_t;
using Wide=__int128_t;
inline void need(bool b,const char* s="angle validation failed") {if(!b) throw std::logic_error(s);}
inline Wide magnitude(Wide x){return x<0?-x:x;}
inline Wide gcd2(Wide x,Wide y) {
    x=magnitude(x); y=magnitude(y);
    while(y) {Wide z=x%y;x=y;y=z;}
    return x;
}
struct Stats {
    T intersections=0, retained=0, crossings=0, lines=0, points=0, drops=0,
      dropLine=0, dropPoint=0, ranges=0, quotients=0, conflicts=0;
    ~Stats() {
        std::fprintf(stderr,"AngleAudit %lld %lld %lld %lld %lld %lld %lld %lld %lld %lld %lld\n",
            (long long)intersections,(long long)retained,(long long)crossings,
            (long long)lines,(long long)points,(long long)drops,(long long)dropLine,
            (long long)dropPoint,(long long)ranges,(long long)quotients,(long long)conflicts);
    }
};
inline Stats stats;
template<class P> void guard(const P& p) {
    constexpr T limit=T(1)<<40;
    need(magnitude(p.x)<=limit && magnitude(p.y)<=limit && 0<p.h&&p.h<=limit,"point bound");
}
template<class P> Wide sign(const P& p,const P& r) {
    return Wide(p.x)*r.x+Wide(p.y)*r.y+Wide(p.h)*r.h;
}
template<class P> bool same(const P& p,const P& q) {
    return Wide(p.x)*q.h==Wide(q.x)*p.h && Wide(p.y)*q.h==Wide(q.y)*p.h;
}
template<class P> std::array<Wide,3> lineOf(const P& a,const P& b) {
    return {Wide(a.y)*b.h-Wide(a.h)*b.y,Wide(a.h)*b.x-Wide(a.x)*b.h,
            Wide(a.x)*b.y-Wide(a.y)*b.x};
}
template<class P> Wide turn(const P& a,const P& b,const P& d) {
    auto l=lineOf(a,b);
    return l[0]*d.x+l[1]*d.y+l[2]*d.h;
}
// Rebuild the convex hull in lexicographic order. Do not use the vertex
// ordering supplied by the original clipper.
template<class P> std::vector<P> hull(std::vector<P> input) {
    for(auto v:input) guard(v);
    std::sort(input.begin(),input.end(),[](P a,P b){
        Wide x=Wide(a.x)*b.h-Wide(b.x)*a.h;
        return x? x<0: Wide(a.y)*b.h<Wide(b.y)*a.h;
    });
    input.erase(std::unique(input.begin(),input.end(),same<P>),input.end());
    if(input.size()<3) return input;
    std::vector<P> out;
    for(int k=0;k<2;++k) {
        const auto base=out.size();
        for(P p:input) {
            while(out.size()>=base+2 && turn(out[out.size()-2],out.back(),p)<=0)
                out.pop_back();
            out.push_back(p);
        }
        out.pop_back();
        std::reverse(input.begin(),input.end());
    }
    return out;
}
// side=-1,0,+1 for intersection with <=, =, >= zero. Convex hull vertices
// on the retained side and every strict crossing must survive.
template<class P> void clipped(const std::vector<P>& input,P r,int side,const std::vector<P>& out) {
    ++stats.intersections;
    auto accept=[&](Wide x){return side?side*x>=0:x==0;};
    for(auto p:out) {guard(p);need(accept(sign(p,r)));}
    auto v=hull(input);
    if(v.empty()) {need(out.empty());return;}
    auto q=v.back();
    for(auto p:v) {
        Wide a=sign(p,r),b=sign(q,r);
        if(accept(a)) {
            ++stats.retained;
            need(std::any_of(out.begin(),out.end(),[&](P t){return same(p,t);}));
        }
        if((a<0&&b>0)||(a>0&&b<0)) {
            ++stats.crossings;
            need(std::any_of(out.begin(),out.end(),[&](P t){
                return !sign(t,r) && !turn(q,p,t);
            }));
        }
        q=p;
    }
    auto result=hull(out);
    stats.lines+=result.size()==2;
    stats.points+=result.size()==1;
}
// Positive group uses A,B with the same residue mod 6. Negative group uses
// the two positive exponents of x,y, hence opposite residues.
template<class P> void excluded(const std::vector<P>& v,bool positive,bool half=false) {
    if(v.empty()) return;
    ++stats.drops;
    auto w=hull(v);
    auto all=[&](auto f){return std::all_of(w.begin(),w.end(),f);};
    bool global=all([](P p){return p.x<=0;}) || all([](P p){return p.y<=p.x;})
                  || all([](P p){return p.x+p.y>=11*p.h;});
    if(!positive) {
        global|=all([](P p){return p.y<=2*p.h;}) || all([](P p){return p.y-p.x>=9*p.h;});
        if(!half) global|=all([](P p){return 2*(p.x+p.y)==11*p.h;});
    }
    if(global) return;
    auto invalidThird=[&](P p,int j){return 3*(p.y+(positive?p.x:-p.x))==j*11*p.h;};
    if(w.size()==1) {
        ++stats.dropPoint;
        P p=w[0];
        T den=11*p.h;
        T h=std::lcm(den/std::gcd<T>(den,p.x),den/std::gcd<T>(den,p.y));
        T x=T(Wide(p.x)*h/den),y=T(Wide(p.y)*h/den);
        need(h<18||h%6||std::gcd<T>(x,6)!=1||(x+(positive?-y:y))%6 ||
            invalidThird(p,1)||invalidThird(p,2));
        return;
    }
    ++stats.dropLine;
    need(w.size()==2);
    auto [a,b,c]=lineOf(w[0],w[1]);
    Wide d=gcd2(gcd2(a,b),c);
    need(d>0);
    need((a+(positive?b:-b))/d%6 ||
        all([&](P p){return invalidThird(p,1);}) ||
        all([&](P p){return invalidThird(p,2);}));
}
inline void bounds(T x,T y,T w,T a,T b,T scale,T low,T high) {
    Wide t=(Wide(a)*x+Wide(b)*y)*scale;
    need(w>0 && Wide(low)*w<=t && t<=Wide(high)*w);
    ++stats.ranges;
}
template<class Points,class Fold> void positive_fold(const Points& v,Fold f) {
    if(!f.h && !f.a && !f.b) return;
    need(!v.empty());
    for(auto p:v) {
        guard(p);
        if(f.h) {
            need(Wide(f.h)*p.x==11*Wide(f.a)*p.h && Wide(f.h)*p.y==-11*Wide(f.b)*p.h);
        } else {
            Wide t=Wide(f.a)*p.x-Wide(f.b)*p.y;
            need(t%(11*p.h)==0);
            Wide base=(Wide(f.a)*v[0].x-Wide(f.b)*v[0].y)/(11*v[0].h);
            need(base==t/(11*p.h));
        }
    }
    ++stats.quotients;
}
template<class Points> void negative_fold(const Points& v,T u,T w) {
    need(!v.empty());
    auto p=v.front();
    auto base=Wide(u)*p[0]-Wide(w)*p[1];
    for(auto a:v) {
        auto t=Wide(u)*a[0]-Wide(w)*a[1];
        need(a[2]>0 && t%(11*a[2])==0 && t/(11*a[2])==base/(11*p[2]));
    }
    ++stats.quotients;
}
template<class Rows,class Id,class Weights> void conflict(const Rows& rows,Id indices,Weights lambda) {
    for(int j=0;j<4;j++) need(lambda[j]>=0&&lambda[j]<(T(1)<<41));
    for(int x:{-2,2}) for(int y:{-2,2}) for(int z:{-1,1}) {
        Wide sum=0;
        for(int j=0;j<4;j++) {
            const auto& a=rows.at(indices[j]);
            sum+=Wide(lambda[j])*(Wide(x)*a.x+Wide(y)*a.y+Wide(z)*a.z+a.d);
        }
        need(sum>0);
    }
    ++stats.conflicts;
}
}
