// Independent exact cover on actual masks. Only the temporary programs
// created by paired_trace.py include this header. OUTER means negative center.
#pragma once
#include <tuple>
#include <iostream>
#include <memory>
namespace Paired {
#include "local_graph.hpp"
using LL=long long;
struct Stats {
    LL graphs=0, queries=0, failed=0, rootX=0, strip=0, folded=0;
    LL extra=0, force=0, conflict=0, joint=0, restarts=0, nodes=0, maxnodes=0;
    ~Stats(){
        cerr<<"Paired "<<graphs<<" "<<queries<<" "<<failed<<" "<<rootX<<" "
            <<strip<<" "<<folded<<" "<<extra<<" "<<force<<" "<<conflict<<" "
            <<joint<<" "<<restarts<<" "<<nodes<<" "<<maxnodes<<"\n";
    }
};
static Stats stats;

static const Graph& get(const Local& q,int radius){
    using Key=tuple<int,int,int,int,bool>;
    static map<Key,unique_ptr<Graph>> table;
#ifdef OUTER
    int a=q.D,b=q.E,m=0;
    bool strip=q.half;
    auto& cols=q.col;
#else
    int a=q.fold.a,b=q.fold.b,m=q.fold.h;
    bool strip=false;
    auto& cols=q.cols;
#endif
    auto& p=table[{radius,a,b,m,strip}];
    if(!p){
        check(q.xy[0]==Pos{0,0});
        p=make_unique<Graph>(radius,a,b,m,strip,q.xy,q.mid,q.rows,cols);
        for(const auto& hit:p->hit)
            for(size_t k=0;k<hit.size();++k)
                check(find(hit.begin(),hit.begin()+k,hit[k])==hit.begin()+k);
        ++stats.graphs;
    }else{
        check(p->m==q.mid&&p->n==int(cols.size())&&p->labels==q.xy);
    }
    return *p;
}

struct Board {
    const Graph* g;
    vector<unsigned char> used;
#ifdef OUTER
    // The occupied member with the earliest stamp wins a tie.
    vector<int> age;
    int clock=0;
    bool root=false;
#endif
    vector<unsigned char> allowed;
    // Each bit requests ONE of the two rows of a pair. The exact row
    // to fill is read from used. The zero pair must have both rows.
    vector<uint64_t> pairs;
    Board(const Graph& g,const vector<int>& ban):g(&g),used(g.stop),allowed(g.n),pairs((g.m+127)/128){
        pairs[0]=1;
#ifdef OUTER
        age.resize(g.stop);
#endif
        check(int(ban.size())==g.n);
        for(int j=0;j<g.n;++j)allowed[j]=!ban[j];
    }
    bool free(int j)const{
        if(!allowed[j])return false;
        for(int i:g->hit[j])if(used[i])return false;
        return true;
    }
    void toggle(int j){
        for(int i:g->hit[j]){
            used[i]^=1;
#ifdef OUTER
            if(used[i])age[i]=++clock;
            else --clock;
#endif
            if(i>=2&&i<g->m)pairs[i/128]^=uint64_t(1)<<((i/2)%64);
        }
        if(used[0]&&used[1])pairs[0]&=~uint64_t(1);
        else pairs[0]|=1;
    }
};
struct Task {
    vector<Board> boards;
    // incompatible[i][u] is a bit mask of other boards on which the
    // same reflected column cannot be used simultaneously.
    vector<vector<unsigned>> incompatible;
    vector<unsigned> selected;
    void add(const Graph& graph,const vector<int>& ban){
        boards.emplace_back(graph,ban);
    }
    // If a new column covers one row, the partner must be covered by
    // the same column, be present, or have some disjoint available column.
    vector<unsigned char> reduce(int i)const{
        const auto& b=boards[i];
        const auto& g=*b.g;
        vector<unsigned char> ok(g.n);
        for(int j=0;j<g.n;++j)
            ok[j]=b.free(j)&&(selected.empty()||!(selected[j]&incompatible[i][j]));
        bool change;
        do{
            change=false;
            for(int j=0;j<g.n;++j)if(ok[j]){
                const auto& rows=g.hit[j];
                for(int r:rows){
                    if(r>=g.m||b.used[r^1]||find(rows.begin(),rows.end(),r^1)!=rows.end())continue;
                    bool found=false;
                    for(int k:g.inc[r^1])if(ok[k]){
                        bool disjoint=true;
                        for(int x:g.hit[k])
                            if(find(rows.begin(),rows.end(),x)!=rows.end())disjoint=false;
                        if(disjoint){found=true;break;}
                    }
                    if(!found){
                        change=true;
                        ok[j]=0;
                        break;
                    }
                }
            }
        }while(change);
        return ok;
    }
    // For long searches, restart at the root with the disjoint-support
    // check at every node. A timeout never implies a contradiction.
    bool slow=false,interrupted=false;
    LL limit=0;
    bool solve(){
        ++stats.nodes;
        if(!slow&&stats.nodes>limit){interrupted=true;return true;}
        int best=4,index=-1,options[3]={},rank=0;
        for(int i=0;i<int(boards.size());++i){
            auto& b=boards[i];
            vector<unsigned char> candidates;
            if(slow)candidates=reduce(i);
            for(int w=0;w<int(b.pairs.size());++w){
                uint64_t t=b.pairs[w];
                while(t){
                    int x=128*w+2*__builtin_ctzll(t);
                    t^=uint64_t(1)<<((x/2)%64);
                    int from=x+int(b.used[x]);
                    int last=x==0&&!b.used[1]?1:from;
                    for(int row=from;row<=last;++row){
                        int choices[3],number=0;
                        for(int j:b.g->inc[row]){
                            if(slow?!candidates[j]:!b.free(j))continue;
                            if(!selected.empty()&&(selected[j]&incompatible[i][j]))continue;
                            choices[number++]=j;
                        }
                        if(!number)return false;
#ifdef OUTER
                        int priority=(row<2&&!b.root)?row-2:b.age[row^1];
#else
                        int priority=0;
#endif
                        if(number<best||(number==best&&priority<rank)){
                            rank=priority;
                            best=number;index=i;
                            copy_n(choices,number,options);
                        }
                    }
                }
            }
        }
        if(index<0)return true;
        auto& b=boards[index];
        for(int k=best;k-->0;){
            int u=options[k];
            if(!selected.empty())selected[u]^=1u<<index;
            b.toggle(u);
            bool ok=solve();
            b.toggle(u);
            if(!selected.empty())selected[u]^=1u<<index;
            if(ok)return true;
        }
        return false;
    }
    void refute(bool X){
        check(!boards.empty()&&boards.size()<=5);
        if(X)for(auto& b:boards){
            if(!b.free(0))return;
#ifdef OUTER
            b.root=true;
#endif
            b.toggle(0);
        }
        LL before=stats.nodes;
#ifdef OUTER
        limit=before+51000;
#else
        limit=before+160;
#endif
        bool sat=solve();
        if(interrupted){++stats.restarts;slow=true;sat=solve();}
        if(sat)throw logic_error("paired: an actual rejected mask is satisfiable");
        stats.maxnodes=max(stats.maxnodes,stats.nodes-before);
    }
};
static void check_one(const Local& q,int radius,const vector<int>& ban,bool X){
    const Graph& graph=get(q,radius);
    Task t;
    t.add(graph,ban);
    t.refute(X);
}
static bool observed(const Local& q,int radius,bool X,bool answer,const vector<int>& v){
    ++stats.queries;
    if(answer)return true;
    ++stats.failed;
    stats.rootX+=X;
#ifdef OUTER
    stats.strip+=q.half;
    stats.folded+=bool(q.D||q.E);
    vector<int> ban(v.size());
    for(int i=0;i<int(v.size());++i)ban[i]=(v[i]==0); // -1 was not inspected
    check_one(q,radius,ban,X);
#else
    stats.folded+=bool(q.fold.h||q.fold.a||q.fold.b);
    check_one(q,radius,v,X);
#endif
    return false;
}
} // namespace Paired
