#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using namespace std;
using I=int64_t;
inline void verify(bool b){if(!b)throw logic_error("direct orbit certificate failure");}

// In the P row at s the choices are P_s,P_{s-a},P_{s-b}. The M row
// uses M_s,M_{s+a},M_{s+b}. One choice on either side forces occupancy
// on the other. An optional pair of rows may instead be entirely blank.
struct Cyclic {
    int h;
    using Triple=array<int,3>;
    vector<Triple> cols,rows;
    vector<int> off,st,deg,need;
    vector<pair<int*,int>> log;
    int size=0,visits=0,limit=800;
    I calls=0,over=0;
    Cyclic(int n):h(n),cols(2*h),rows(2*h),off(2*h),st(2*h),deg(2*h),need(2*h){
        log.reserve(16*h);
    }
    void setup(int a,int b){
        verify(0<a&&a<b&&b<h);
        for(int i=0;i<2*h;i++){
            int d=i&1?-2:2;
            cols[i]={i,(i+d*a+2*h)%(2*h),(i+d*b+2*h)%(2*h)};
            rows[i]={i,(i-d*a+2*h)%(2*h),(i-d*b+2*h)%(2*h)};
        }
    }
    void edit(int& v,int x){log.emplace_back(&v,v);v=x;}
    void undo(size_t k){
        while(log.size()>k){
            auto [v,x]=log.back();*v=x;log.pop_back();
        }
    }
    bool cut(int u){
        if(off[u])return true;
        edit(off[u],1);
        for(int i:cols[u]){
            edit(deg[i],deg[i]-1);
            if(!deg[i]&&st[i]!=2){
                if(st[i]==1)return false;
                for(int k:rows[i^1])if(!cut(k))return false;
            }
        }
        return true;
    }
    bool take(int u){
        if(off[u])return false;
        for(int i:cols[u]){
            if(st[i]==2)return false;
            edit(st[i],2);
        }
        for(int i:cols[u]){
            int j=i^1;
            if(!st[j]){
                if(!deg[j])return false;
                edit(st[j],1);
                verify(size<2*h);
                need[size]=j;edit(size,size+1);
            }
            for(int v:rows[i])if(!cut(v))return false;
        }
        return true;
    }
    bool search(){
        if(++visits>limit){++over;return true;}
        int low=4,k=-1;
        for(int a=size-1;a>=0;--a){
            int i=need[a];
            if(st[i]==1&&deg[i]<low){
                k=i;low=deg[i];if(low==1)break;
            }
        }
        if(k<0)return true;
        size_t n=log.size();
        for(int u:rows[k])if(!off[u]){
            if(take(u)&&search())return true;
            undo(n);
        }
        return false;
    }
    void start(){
        ++calls;
        log.clear();visits=0;
        fill(st.begin(),st.end(),0);
        fill(deg.begin(),deg.end(),3);
        fill(off.begin(),off.end(),0);
        size=2;st[0]=st[1]=1;need[0]=0;need[1]=1;
    }
    bool gap(int g,int b=0){
        start();
        for(int j=1;j<h;j++)if(j<g||h-j<b)
            for(int u:rows[2*j])if(!cut(u))return false;
        return search();
    }
    // At z=2h*T in a unit open interval, use its midpoint v/2.
    // l is the forward exclusion length in units of 1/(2h).
    bool x(int sign,int v,int l,bool pair=true){
        start();
        for(int k=1;2*k<l;k++)if(!cut(sign>0?2*k:2*h-2*k))return false;
        if(pair){
            int j=sign>0?(v+1)/2%h:v/2%h;
            for(int d=1;d<l;d+=2){
                if(!cut(2*j+1))return false;
                j+=sign;
                if(j<0)j+=h;
                if(j>=h)j-=h;
            }
        }
        return take(0)&&search();
    }
};
