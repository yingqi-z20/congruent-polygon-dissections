// Vertical shift restrictions in ../shape/README.md and ../奇偶耦合.md.
// A positive return from survives() means that this test is inconclusive.
#pragma once
#include "moments.hpp"

namespace shapes {
using Int=long long;
using Wide=__int128;
using Mask128=unsigned __int128;
using H=array<int,7>;
using P=array<int,2>;
using Order=array<int,5>;
inline H gap(int i,int j){
    H v{};
    for(int k=1;k<5;++k) v[k]=(k<=i)-(k<=j);
    return v;
}
inline H mix(int a,H x,int b,H y){
    H v{};
    for(int k=1;k<5;++k) v[k]=a*x[k]+b*y[k];
    return v;
}
inline P sub(P a,P b){return {a[0]-b[0],a[1]-b[1]};}
inline int det(P a,P b){return a[0]*b[1]-a[1]*b[0];}

// A ray on h=0, represented using the three linear forms x,y,w.
// mask records which strict inequalities vanish on this ray.
struct Row {
    Int x,y,w;
    Mask128 mask;
};
struct Plane {
    H h,x,y,w;
    vector<moments::Row> options;
    // Test whether (a*x+b*y)/w can be integral in the required parity.
    bool ratio(const vector<Row>& rows,int a,int b,int mask,Mask128 strict,bool narrow)const{
        auto allowed=[&](Int q){return mask & (1<<((q%12+12)%12));};
        bool pos=false,neg=false;
        Int d=0,t=0;
        for(auto r:rows) if(r.w){
            if(!d) {d=r.w;t=a*r.x+b*r.y;}
            pos|=r.w>0;
            neg|=r.w<0;
        }
        if(!d) return false;
        bool constant=true;
        for(auto r:rows) if(Wide(d)*(a*r.x+b*r.y)!=Wide(t)*r.w) constant=false;
        if(constant) return t%d==0 && allowed(t/d);
        if(narrow) return false;
        if(pos && neg) return true;
        // If necessary, reverse both numerator and denominator. An extreme
        // ray with infinite quotient is conservatively retained.
        Int low=0,high=0;
        bool seen=false;
        for(auto r:rows){
            Int u=a*r.x+b*r.y, v=r.w;
            if(!v) {
                if(u) return true;
                continue;
            }
            if(v<0){u=-u;v=-v;}
            Int q=u/v;
            Int l=q+(u%v>0),h=q-(u%v<0);
            if(!seen){low=l;high=h;seen=true;}
            else {low=min(low,l);high=max(high,h);}
        }
        if(low>high) return false;
        if(high-low>=24) return true;
        for(Int k=low;k<=high;++k) if(allowed(k)) {
            bool above=false,below=false;
            Mask128 common=strict;
            Row root{};
            for(auto r:rows) {
                Wide s=Wide(a)*r.x+Wide(b)*r.y-Wide(k)*r.w;
                above|=s>0;below|=s<0;
                if(s==0) {
                    common&=r.mask;
                    if(r.w) root=r;
                }
            }
            if(above && below) return true;
            // At an endpoint only zero rays can contribute. Their
            // projection onto (x,w) must still have rank two.
            if(!common && root.w) for(auto r:rows)
                if(Wide(a)*r.x+Wide(b)*r.y==Wide(k)*r.w &&
                   Wide(r.x)*root.w!=Wide(root.x)*r.w) return true;
        }
        return false;
    }

    // Intersect the cone with h=0. Include all opposite-sign pairs,
    // even if the resulting ray is a redundant generator.
    bool possible(const vector<array<int,7>>& rays,
                  const vector<Mask128>& masks,Mask128 strict,int rank)const {
        struct Hit{Row r;Int v;};
        vector<Hit> positive,negative;
        vector<Row> slice;
        auto dot=[](const H &u,const H &v){
            Int s=0;
            for(int j=1;j<5;++j) s+=Int(u[j])*v[j];
            return s;
        };
        for(int i=0;i<int(rays.size());++i){
            auto &p=rays[i];
            Row r{dot(x,p),dot(y,p),dot(w,p),masks[i]};
            Int v=dot(h,p);
            if(v>0)positive.push_back({r,v});
            else if(v<0)negative.push_back({r,v});
            else slice.push_back(r);
        }
        if(positive.size()*negative.size()>10000) return true;
        for(auto [p,a]:positive)for(auto [q,b]:negative)
            slice.push_back({a*q.x-b*p.x,a*q.y-b*p.y,a*q.w-b*p.w,p.mask&q.mask});
        Mask128 common=strict;
        Row base{};
        for(auto r:slice){
            common&=r.mask;
            if(r.w)base=r;
        }
        if(common || !base.w) return false;
        // x,w must be rationally independent in the putative tiling.
        bool independent=false;
        for(auto r:slice) if(Wide(r.x)*base.w!=Wide(base.x)*r.w) independent=true;
        if(!independent)return false;
        bool narrow=(rank<=2 || (rank==3 && (!positive.empty()||!negative.empty())));
        for(auto [a,b,mask]:options)if(ratio(slice,a,b,mask,strict,narrow))return true;
        return false;
    }
};

struct List {
    vector<Plane> planes;
    vector<array<H,2>> fixed;
    List(const string &key) {
        Order I={0,1,2,3,4};
        do {
            int k=I[0],i=I[1],j=I[2],l=I[3],m=I[4];
            auto parity=[&](int a){return int(key[a]!=key[k]);};
            if(i<j && l<m){
                H x=gap(i,k),y=gap(l,k),w=mix(1,x,1,gap(j,k));
                int pw=parity(i)^parity(j);
                for(int rho=0;rho<3;++rho) {
                    if((parity(l)^parity(m))!=(rho*pw)%2)continue;
                    H h=mix(1,mix(1,y,1,gap(m,k)),-rho,w);
                    auto choices=moments::choices(key,I,rho,parity(i),parity(l),pw);
                    if(!choices.empty())planes.push_back({h,x,y,w,choices});
                }
            }
            for(int f:{6,13}){
                array<P,5> points=f==6?
                    array<P,5>{{{0,0},{3,0},{0,2},{-2,2},{3,-1}}}:
                    array<P,5>{{{0,0},{1,0},{3,13},{3,12},{-1,-8}}};
                bool ok=false;
                for(int a=0;a<2;++a)for(int b=0;b<2;++b){
                    bool same=true;
                    for(int t=0;t<5;++t) if(abs((points[t][0]*a+points[t][1]*b)%2)!=parity(I[t])) same=false;
                    ok|=same;
                }
                if(!ok || moments::fixedFails(key,I,points))continue;
                array<H,2> eq;
                for(int t=3;t<=4;++t)
                    eq[t-3]=mix(f,gap(I[t],k),-1,
                        mix(det(points[t],points[2]),gap(i,k),det(points[1],points[t]),gap(j,k)));
                fixed.push_back(eq);
            }
        }while(next_permutation(I.begin(),I.end()));
    }
    template<class Region> vector<array<H,2>> candidates(const Region& c,int rank=4)const{
        auto excludes=[&](H h){return c.accepts(h,true)||c.accepts(mix(-1,h,0,h),true);};
        vector<array<H,2>> out;
        for(auto &eq:fixed) if(!excludes(eq[0]) && !excludes(eq[1])) out.push_back(eq);
        vector<H> r;vector<Mask128> masks;
        set<H> distinct;
        for(auto &p:planes) if(!excludes(p.h)){
            if(r.empty())for(auto &ray:c.rays) {
                r.push_back(ray.p);
                masks.push_back(ray.tight);
            }
            H h=min(p.h,mix(-1,p.h,0,p.h));
            if(!distinct.count(h)&&p.possible(r,masks,c.strict,rank)){distinct.insert(h);out.push_back({h,{}});}
        }
        return out;
    }
    template<class Region> bool survives(const Region &c,int rank=4)const {
        auto excludes=[&](H h){return c.accepts(h,true)||c.accepts(mix(-1,h,0,h),true);};
        for(auto &eq:fixed) if(!excludes(eq[0]) && !excludes(eq[1])) {
            if(rank>2)return true;
            auto zero=[&](H h){return c.accepts(h,false)&&c.accepts(mix(-1,h,0,h),false);};
            if(zero(eq[0]) && zero(eq[1]))return true;
        }
        vector<H> r;vector<Mask128> masks;
        for(auto &p:planes) if(!excludes(p.h)){
            if(r.empty())for(auto &ray:c.rays) {
                r.push_back(ray.p);
                masks.push_back(ray.tight);
            }
            if(p.possible(r,masks,c.strict,rank))return true;
        }
        return false;
    }
};
} // namespace shapes
