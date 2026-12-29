#pragma once
#include "project.hpp"
// Cut the orbit at a complete Y contact, using s=ta-l(a+b) in [-S,0].
// A node stores the entire set of occupied l on layer t. Its successors
// are all decompositions into single positions and consecutive pairs.
// Both directions are checked with a common state on layer zero.
#include <cstdint>
struct Walk {
    using Bits=uint64_t;
    static constexpr int OFFSET=16;
    static constexpr int WIDTH=11;
    static constexpr int DEPTH=14;
    struct Slot{
        Arc s;
        Center c;
        int tag[2]={-1,-1};
        bool ok[2]={};
    };
    struct Edge{
        int child;
        Bits here,there;   // singles in the current layer and in the next layer
    };
    struct Node{
        int t,sign;
        Bits state;
        Center ctr;
        vector<Edge> edges;
        int tag=-1;
        bool ok=false;
    };
    int j=0,depth=0,serial=0;
    I S=0;
    bool enabled=false;
    array<Bits,2*DEPTH+1> legal{};
    array<array<Slot,48>,2*DEPTH+1> slots{};
    vector<pair<int,int>> roots;
    vector<Node> nodes;
    array<map<Bits,int>,2*DEPTH+2> index;
    static int first(Bits v){ck(v!=0);return __builtin_ctzll(v);}
    static Bits bit(int k){ck(k>=0&&k<48);return Bits(1)<<k;}
    Slot& slot(int t,int k){
        ck(abs(t)<=depth&&0<=k&&k<48);
        return slots[DEPTH+t][k];
    }
    // A finite lifted orbit has equally many occupied positions in all
    // three residue classes of l modulo 3. This only prunes layer zero.
    static bool balanced(Bits mask){
        int r[3]{};
        while(mask){++r[first(mask)%3];mask&=mask-1;}
        return r[0]==r[1]&&r[1]==r[2];
    }
    static Center hull(Center x,Center y){
        if(!x.possible())return y;
        if(!y.possible())return x;
        return {min(x.l,y.l),max(x.r,y.r)};
    }
    int build(int t,int sign,Bits state){
        if(state&~legal[DEPTH+t])return -1;
        auto& table=index[2*abs(t)+(sign>0)];
        auto [it,fresh]=table.emplace(state,-1);
        if(!fresh)return it->second;
        Center ctr;
        for(Bits v=state;v;v&=v-1)if(!ctr.meet(slot(t,first(v)).c))return -1;
        Node u{t,sign,state,ctr,{}};
        if(abs(t)<depth){
            Center all{1,0};
            auto extend=[&](auto&& rec,Bits left,Bits target,Bits a,Bits b)->void{
                if(target&~legal[DEPTH+t+sign])return;
                if(!left){
                    int child=build(t+sign,sign,target);
                    if(child<0)return;
                    Center c=ctr;
                    if(!c.meet(nodes[child].ctr))return;
                    all=hull(all,c);
                    u.edges.push_back({child,a,b});
                    return;
                }
                int k=first(left);
                Bits x=bit(k),y=bit(k+1);
                // P at k on the lower layer fills k,k+1 on the upper.
                // M at k on the upper fills k-1,k on the lower.
                Bits pair=x|bit(k+sign);
                if(!(target&pair))rec(rec,left^x,target|pair,a|x,b);
                Bits single=sign>0?y:x;
                if((left&y)&&!(target&single))
                    rec(rec,left^x^y,target|single,a,b|single);
            };
            extend(extend,state,0,0,0);
            if(u.edges.empty())return -1;
            u.ctr=all;
        }
        int id=int(nodes.size());
        nodes.push_back(std::move(u));it->second=id;
        return id;
    }
    bool init(const Region& v,int J,Center& center,int reach=DEPTH){
        ck(!enabled&&0<reach&&reach<=DEPTH&&J<=15);
        if(!J||v.bounds(0,1).r>=(J+1)*F)return true;
        S=(18-J)*F;
        I dl=v.bounds(1,1).l;
        if(dl<=0||S>=WIDTH*dl)return true;
        j=J;depth=reach;enabled=true;
        int last=int(S/dl);
        // Along a path growing from layer 0, each new slot differs from
        // some old slot by at most 1, so these finite bounds suffice.
        for(int t=-depth;t<=depth;t++)
            for(int l=min(t,0);l<=last+max(t,0);l++){
                int k=OFFSET+l;
                Slot& w=slot(t,k);
                w.s=v.bounds(t-l,-l);
                if(w.s.l>0||w.s.r< -S)continue;
                w.c=center;
                if(w.c.meet(Center::row(w.s,j)))legal[DEPTH+t]|=bit(k);
            }
        Center all{1,0};
        for(Bits q=1;q<(Bits(1)<<(last+1));q+=2){
            Bits m=q<<OFFSET;
            if((m&~legal[DEPTH])||!balanced(m))continue;
            int a=build(0,1,m);
            if(a<0)continue;
            int b=build(0,-1,m);
            if(b<0)continue;
            Center c=nodes[a].ctr;
            if(!c.meet(nodes[b].ctr))continue;
            all=hull(all,c);
            roots.emplace_back(a,b);
        }
        return center.meet(all);
    }
    template<class Pass> bool run(Pass pass){
        if(!enabled)return true;
        ck(serial<2000000000);
        ++serial;
        auto test=[&](int t,int sign,Bits mask){
            for(Bits v=mask;v;v&=v-1){
                auto& p=slot(t,first(v));int i=sign<0;
                if(p.tag[i]!=serial){
                    p.tag[i]=serial;
                    p.ok[i]=pass(p.s,sign);
                }
                if(!p.ok[i])return false;
            }
            return true;
        };
        auto dfs=[&](auto&& rec,int id)->bool{
            Node& u=nodes[id];
            if(abs(u.t)==depth)return true;
            if(u.tag==serial)return u.ok;
            u.tag=serial;
            for(auto& e:u.edges)
                if(test(u.t,u.sign,e.here)&&test(u.t+u.sign,-u.sign,e.there)&&rec(rec,e.child))
                    return u.ok=true;
            return u.ok=false;
        };
        for(auto [p,q]:roots)if(dfs(dfs,p)&&dfs(dfs,q))return true;
        return false;
    }
};
