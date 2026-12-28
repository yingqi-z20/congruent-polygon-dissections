// Differential tests of the two hexagonal-grid solvers.
// Compile twice, with and without -DOUTER. See replay.py.
// OUTER disallows double use of a row even outside the enforced radius.
#ifdef OUTER
#include "../../oddsmall/negative11/local.hpp"
#else
#include "../mixed/logic.hpp"
#endif
#include <iostream>
#include <set>
#include <random>
#include <climits>
using namespace std;
#include "local_graph.hpp"
static mt19937 rng(1195);
static long long tests=0, feasible=0, truncated=0, positive=0;

static void compare(int r,int a=0,int b=0,int h=0,bool strip=false){
#ifdef OUTER
    check(!h);
    Local L(r,strip,a,b);
    Graph graph(r,a,b,h,strip,L.xy,L.mid,L.rows,L.col);
#else
    check(!strip);
    Logic L(r,{a,b,h});
    Graph graph(r,a,b,h,strip,L.xy,L.mid,L.rows,L.cols);
#endif
    if(r>2)return;
    vector<unsigned char> allowed(graph.n);
    auto one=[&](bool X){
        if(X)allowed[0]=1;
        bool ref=graph.oracle(allowed,X);
        auto solve=[&](int budget){
            auto ok=[&](int j){return bool(allowed[j]);};
#ifdef OUTER
            L.budget=budget;
            bool ans=L.test(X,ok);
            bool over=L.visited>budget;
            if(ans&&!over){
                check(0<=L.deep&&L.deep<=int(L.chosen.size()));
                graph.solution(allowed,X,{L.chosen.begin(),L.chosen.begin()+L.deep});
            }
#else
            L.maxsteps=budget;
            bool ans=L.run(ok,X?0:-1);
            bool over=L.visits>budget;
            if(ans&&!over)graph.solution(allowed,X,L.sol);
#endif
            if(over){check(ans && budget<INT_MAX);++truncated;}
            else check(ans==ref);
            if(budget==INT_MAX){tests++;feasible+=ref;positive+=X;}
        };
        solve(INT_MAX);
        solve(1);
    };
    if(r==1){
        check(graph.m<=14);
        for(int mask=0;mask<(1<<graph.m);mask++){
            // Exhaust all subsets of inner rows that may be touched.
            for(int j=0;j<graph.n;j++){
                allowed[j]=1;
                for(int i:graph.hit[j])if(i<graph.m&&!(mask&(1<<i)))allowed[j]=0;
            }
            one(false);one(true);
        }
    }
    for(int loop=0;loop<4096;loop++){
        for(auto &v:allowed)v=int(rng()%10)<loop%11;
        one(false);one(true);
    }
}

int main(){
    for(int r:{1,2,3,4,5,6,7,8,9}){
        compare(r);
        compare(r,5,-7);
        compare(r,2,2);
        compare(r,0,6);
#ifdef OUTER
        compare(r,0,0,0,true);
        compare(r,-5,7);
#else
        compare(r,13,-79,132);
        compare(r,1,-7,18);
#endif
    }
#ifdef OUTER
    cout<<"negative/local";
#else
    cout<<"mixed/logic";
#endif
    cout<<" graphs=54 comparisons="<<tests<<" Y="<<tests-positive<<" X="<<positive
        <<" feasible="<<feasible<<" budget_exceeded="<<truncated<<'\n';
}
