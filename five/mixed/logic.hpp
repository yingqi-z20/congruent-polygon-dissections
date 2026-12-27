#pragma once
#include "local.hpp"
struct Logic:Local {
    vector<int> off,deg,st,need;
    vector<pair<int*,int>> log;
    int size=0;
    Logic(int r,Fold f={0,0,0}):Local(r,f),off(cn),deg(mid),st(mid),need(mid){ }
    void setv(int &a,int v){log.emplace_back(&a,a);a=v;}
    void back(size_t p){while(log.size()>p){auto [a,b]=log.back();*a=b;log.pop_back();}}
    bool forbid(int u){
        if(off[u])return true;
        setv(off[u],1);
        for(int i:cols[u])if(i<mid){
            setv(deg[i],deg[i]-1);
            if(!deg[i]&&st[i]!=2){
                if(st[i]==1)return false;
                for(int v:rows[i^1])if(!forbid(v))return false;
            }
        }
        return true;
    }
    bool occupy(int u){
        if(off[u])return false;
        for(int i:cols[u])if(i<mid){
            if(st[i]==2)return false;
            setv(st[i],2);
        }
        for(int i:cols[u])if(i<mid){
            if(!st[i^1]){
                if(!deg[i^1])return false;
                setv(st[i^1],1);need[size]=i^1;setv(size,size+1);
            }
            for(int v:rows[i])if(!forbid(v))return false;
        }
        return true;
    }
    bool search(int d){
        if(++visits>maxsteps)return true;
        int best=4,x=-1;
        for(int j=size-1;j>=0;j--){
            int i=need[j];if(st[i]!=1)continue;
            if(deg[i]<best){best=deg[i];x=i;if(best==1)break;}
        }
        if(x<0){sol.assign(use.begin(),use.begin()+d);return true;}
        auto p=log.size();
        for(int u:rows[x])if(!off[u]){
            use[d]=u;
            if(occupy(u)&&search(d+1))return true;
            back(p);
        }
        return false;
    }
    template<class F> bool run(F allowed,int root=-1){
        fill(off.begin(),off.end(),0);fill(deg.begin(),deg.end(),3);
        fill(st.begin(),st.end(),0);visits=0;sol.clear();log.clear();
        st[0]=st[1]=1;need[0]=0;need[1]=1;size=2;
        for(int i=0;i<cn;i++)if(!allowed(i)&&!forbid(i))return false;
        if(root<0)return search(0);
        use[0]=root;
        return occupy(root)&&search(1);
    }
    template<class F> bool gap(F allow){
        return run([&](int u){
            for(int r:cols[u])if(!allow(r/2))return false;
            return true;
        });
    }
};
