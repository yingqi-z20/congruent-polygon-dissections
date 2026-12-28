// Small controls for paired.hpp. Unlike the original recursion or its
// replay this lists every subset of twelve allowed columns, including
// configurations with occupied pairs disconnected from the root.
#ifdef OUTER
#include "../../oddsmall/negative11/local.hpp"
#else
#include "../mixed/logic.hpp"
#endif
#include <random>
#include <set>
#include <climits>
#include "paired.hpp"

using namespace Paired;
using Bits=uint64_t;
static mt19937 gen(250311);
struct Sample {
    vector<int> ban;
    bool y=false;
    vector<Bits> xs;
};

static Sample enumerate(const Graph& g){
    check(g.n>=12&&g.n<64&&g.stop<=128);
    Sample a;
    a.ban.assign(g.n,1);
    set<int> columns={0};
    while(columns.size()<12)columns.insert(gen()%g.n);
    for(int j:columns)a.ban[j]=0;
    // Check all rows by counting contributions directly, not by XOR
    // or by the lock and propagation rules of either of the solvers.
    set<Bits> mirrors;
    for(int s=0;s<(1<<12);++s){
        int t=s;
        unsigned char rows[128]={};
        Bits mask=0;
        bool ok=true;
        for(int j:columns){
            if(t&1){
                if(j%2)mask|=Bits(1)<<j;
                for(int r:g.hit[j])if(++rows[r]>1)ok=false;
            }
            t>>=1;
            if(!ok)break;
        }
        if(!ok||rows[0]!=1||rows[1]!=1)continue;
        for(int k=2;k<g.m;k+=2)if(rows[k]!=rows[k+1])ok=false;
        if(!ok)continue;
        a.y=true;
        if(s&1)mirrors.insert(mask);
    }
    a.xs.assign(mirrors.begin(),mirrors.end());
    return a;
}
static void compare(Task& t,bool X,bool want){
    if(X)for(auto& b:t.boards){
        check(b.free(0));
#ifdef OUTER
        b.root=true;
#endif
        b.toggle(0);
    }
    t.limit=LLONG_MAX;
    check(t.solve()==want&&!t.interrupted);
    t.slow=true;
    check(t.solve()==want&&!t.interrupted);
}

#ifndef OUTER
// Compare the product search with selection of one precomputed word per
// factor. Random conflicts here test only the combinatorial implication.
static void joint(const Graph& g,const vector<Sample>& good){
    int accepted=0;
    check(good.size()>10);
    for(int z=0;z<4096;++z){
        Task t;
        int n=2+z%4;
        t.incompatible.assign(n,vector<unsigned>(g.n));
        t.selected.assign(g.n,0);
        vector<int> ids(n);
        vector<Bits> edges(n*n);
        for(int i=0;i<n;++i){
            ids[i]=(i&&z%7==0)?ids[0]:int(gen()%good.size());
            t.add(g,good[ids[i]].ban);
            for(int j=0;j<i;++j)for(int u=1;u<g.n;u+=2)
                if(z%7==0||gen()%2){
                    edges[n*i+j]|=Bits(1)<<u;
                    t.incompatible[i][u]|=1u<<j;
                    t.incompatible[j][u]|=1u<<i;
                }
        }
        vector<Bits> chosen(n);
        auto join=[&](auto&& self,int i)->bool{
            if(i==n)return true;
            for(Bits bits:good[ids[i]].xs){
                bool ok=true;
                for(int j=0;j<i;++j)if(chosen[j]&bits&edges[n*i+j])ok=false;
                if(ok){
                    chosen[i]=bits;
                    if(self(self,i+1))return true;
                }
            }
            return false;
        };
        bool want=join(join,0);
        accepted+=want;
        compare(t,true,want);
    }
    check(accepted>0&&accepted<4096);
    cout<<"joint 4096 feasible "<<accepted<<'\n';
}
#endif

int main(){
#ifdef OUTER
    Local q(1,false);
    cout<<"negative";
#else
    Local q(1,{0,0,0});
    cout<<"positive";
#endif
    const Graph& g=Paired::get(q,1);
    vector<Sample> good;
    int Y=0;
    for(int j=0;j<4096;++j){
        auto s=enumerate(g);
        for(bool x:{false,true}){
            Task t;
            t.add(g,s.ban);
            bool want=x?!s.xs.empty():s.y;
            compare(t,x,want);
            vector<int> mask=s.ban;
#ifdef OUTER
            for(auto& k:mask)k=1-k;
#endif
            check(observed(q,1,x,want,mask)==want);
        }
        Y+=s.y;
        if(!s.xs.empty())good.push_back(s);
    }
    check(Y>0&&Y<4096&&!good.empty()&&good.size()<4096);
    cout<<" masks 4096 subsets "<<4096*4096<<" Y "<<Y<<" X "<<good.size()<<'\n';
#ifndef OUTER
    joint(g,good);
#endif
}
