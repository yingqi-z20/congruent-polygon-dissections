// Compare direct enumeration of contact sets with the actual Context
// and Pattern constructors. Vertex 0 is already excluded for c>0.
#include "../mixed/joint.hpp"
#include <iostream>
#include <set>
#include <random>
using namespace std;
using Key=pair<int,int>;
using Config=pair<vector<int>,vector<int>>;
using Group=multiset<Config>;

static I dist11(I t){return min(mod(t,N),mod(-t,N));}

int main(){
    map<Key,Group> groups;
    map<Key,int> both;
    int total=0,twins=0;
    for(int mask=0;mask<1024;mask++){
        auto has=[&](int j){return bool(mask&(1<<(j-1)));};
        if(!has(5)&&!has(6))continue;
        vector<int> xs,absent,relative;
        for(int i=1;i<=10;i++)if(has(i))xs.push_back(i);
        // Derive the open-semicircle and diameter tests cyclically.
        int largest=0;
        for(int i:xs){
            int gap=1;
            while(!has((i-1+gap)%11+1))gap++;
            largest=max(largest,gap);
        }
        if(largest<6)continue;
        bool diameter=false;
        for(int i:xs)for(int j:xs)if(abs(i-j)==5||abs(i-j)==6)diameter=true;
        if(diameter)continue;
        const int l=xs.front(),r=xs.back(),d=r-l;
        ck(11-largest==d && d<=4);
        for(int i=1;i<=5;i++)if(!has(i)&&!has(11-i))absent.push_back(i);
        int m=absent.empty()?0:absent.back();
        if(8*(2*m+1)>65)continue;
        ck(0<=m&&m<=3&&4-m<=d);
        if(has(5)&&has(6)){both[{m,d}]++;twins++;}
        if(m+d==4){
            ck(has(5)!=has(6));
            ck((l==m+1&&r==5)||(l==6&&r==10-m));
            ck(int(xs.size())==d+1);
            for(int i:xs)ck(!has(11-i));
        }
        if(m==1&&d==4)ck(has((l+r)/2));
        for(int i:xs)relative.push_back(2*i-l-r);
        groups[{m,d}].emplace(absent,relative);
        ++total;
    }
    ck(total==47&&twins==13&&groups.size()==10);
    mt19937 rng(1147);
    int probes=0;
    for(auto const &entry:groups){
        auto [m,d]=entry.first;
        Context ctx(m,d);
        Group actual;
        for(auto const& p:ctx.P){
            actual.emplace(p.missing,p.occupied);
            for(int i:ctx.A)ck(!i||count(p.missing.begin(),p.missing.end(),i));
            for(int i:ctx.B)ck(count(p.occupied.begin(),p.occupied.end(),i));
            // Additional implication checks for the half-step masks,
            // including both endpoints of positive-width t intervals.
            for(int trial=0;trial<8192;trial++){
                I a=1+rng()%(N/2);
                I b=F+1+rng()%(9*F);
                I t=rng()%N;
                if(a>=b||a+b>=N||t%(F/2)==0||(t+a)%(F/2)==0||(t-b)%(F/2)==0)continue;
                auto clear=[&](I x){
                    for(int g:p.occupied)if(dist11(t+g*F/2-x)<=F)return false;
                    return true;
                };
                if(a<=F&&!clear(b))continue;
                if(!clear(0)&&!clear(-a)&&!clear(b))continue;
                bool ok=true;
                for(int j:p.missing)if(b<=2*j*F && (!clear(-a-j*F)||!clear(b+j*F)))ok=false;
                if(!ok)continue;
                for(Arc band:vector<Arc>{{t-1,t},{t,t+1},{t-F/4,t+F/4}}){
                    ck(p.permits({a,a},{b,b},band,{a+b,a+b}));
                    probes++;
                }
            }
        }
        ck(actual==entry.second);
        cout<<"m="<<m<<" d="<<d<<" sets="<<entry.second.size()<<" both56="<<both[entry.first]<<'\n';
    }
    cout<<"positive candidates="<<total<<" both56="<<twins<<" mask probes="<<probes<<'\n';
}
