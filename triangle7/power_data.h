#pragma once
// Shared integer arithmetic and Laurent expansions for power.md.
// A point or a linear form has components in the order t2,t3,t4,t5,t6,c.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <iostream>
#include <functional>
#include <limits>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using I=int64_t;
using P=array<int,7>;
using V=array<int,6>;
using Point=array<V,2>;
using CRow=array<int,12>;
constexpr P profiles[2]={{0,2,4,0,3,0,3},{0,2,4,0,3,2,5}};
constexpr int ra[6]={1,0,-1,-1,0,1}, rb[6]={0,1,1,0,-1,-1};
int mod(I x,int m=7){int r=x%m;return r<0?r+m:r;}
int root(int q,int r){
    for(int m=7;m<q;m*=7)while((I(r)*r-r+1)%(m*7))r+=m;
    return r;
}
int inverse(int x,int q){
    assert(q>=7&&x%7);
    int a=1,b=mod(x,q);
    for(int e=(q/7)*6-1;e;e/=2){
        if(e&1)a=I(a)*b%q;
        b=I(b)*b%q;
    }
    assert(mod(I(a)*x,q)==1);
    return a;
}
I dot(const V&x,const V&y){I n=0;for(int j=0;j<6;j++)n+=I(x[j])*y[j];return n;}
bool normalize(V&x,int q){
    int d=q,k=-1;
    for(int j=0;j<5;j++){
        int v=gcd(x[j],q);
        if(v<d)d=v,k=j;
    }
    if(x[5]%d)return false;
    if(k>=0){
        int h=inverse(x[k]/d,q);
        for(auto&a:x)a=mod(I(a)*h,q);
    }
    return true;
}
struct Symmetry{
    P p;
    vector<pair<int,P>> moves;
    void init(P pattern){
        p=pattern;
        for(int s:{1,-1})for(int j=0;j<6;j++){
            P a{0,1,2,3,4,5,6};
            do{
                bool valid=true;
                for(int i=0;i<7;i++)if(p[i]!=mod(j+s*p[a[i]],6))valid=false;
                if(valid)moves.emplace_back(s,a);
            }while(next_permutation(a.begin(),a.end()));
        }
    }
    Point canonical(const Point&v,int q)const{
        assert(q>=7);
        int powers[2][6],inv[2];
        for(int j=0;j<2;j++){
            int r=root(q,j?5:3);
            powers[j][0]=1;
            for(int k=1;k<6;k++)powers[j][k]=powers[j][k-1]*r%q;
            inv[j]=inverse(powers[j][2]-1,q);
        }
        Point best{};best[0][0]=q;
        for(auto&move:moves){
            int s=move.first;auto&a=move.second;
            Point z{};
            for(int j=0;j<2;j++){
                auto&x=v[s==1?j:1-j];
                auto get=[&](int i){return a[i]<2?0:x[a[i]-2];};
                int b=mod((get(0)-get(1))*inv[j],q);
                int h=get(0)+b;
                for(int i=2;i<7;i++)z[j][i-2]=mod(get(i)+b*powers[j][p[i]]-h,q);
                z[j][5]=mod(x[5]-h,q);
                bool ok=normalize(z[j],q);
                assert(ok);
            }
            best=min(best,z);
        }
        return best;
    }
};
struct Term{
    V a{},b{},phi[2]{};
    int sign=0,k=0;
    int eval(const V&x,int r,int q)const{return mod(dot(a,x)+I(r)*dot(b,x),q);}
};
// k=0 is D. k=1,2 are the two terms of P_0 with opposite signs.
// k=3,4,5 omit columns (0,1),(0,2),(0,3) of M and append e_+,e_-.
vector<Term> expand(const P&p,int k){
    map<CRow,int>T;
    function<void(int,int,CRow,int)>rec=[&](int h,int mask,CRow v,int sign){
        if(h==6){T[v]+=sign;return;}
        for(int i=0;i<8;i++){
            int j=i==7?6+h%2:(h+p[i])%6;
            if((mask>>j)&1)continue;
            if(k==0&&j>=6)continue;
            if(k>0&&j==0)continue;
            if((k==1||k==2)&&j>=6&&h%2!=k-1)continue;
            if(k>=3&&j==k-2)continue;
            CRow w=v;
            if(i>=2){w[i-2]+=ra[h];w[i+4]+=rb[h];}
            rec(h+1,mask|(1<<j),w,__builtin_parity(unsigned(mask>>j))?-sign:sign);
        }
    };
    rec(0,0,CRow{},k==2?-1:1);
    vector<Term>Z;
    int mass=0;
    for(auto&[v,e]:T)if(e){
        Term t{};t.k=k;t.sign=e;mass+=abs(e);
        for(int j=0;j<6;j++){
            t.a[j]=v[j];t.b[j]=v[j+6];
            t.phi[0][j]=v[j]+3*v[j+6];t.phi[1][j]=v[j]+5*v[j+6];
        }
        Z.push_back(t);
    }
    if(k==0)assert(mass<2*6*343);
    return Z;
}
struct Step{
    vector<Term>T;
    struct Item{int pos,coef,kind,d[2];};
    struct Group{int i,j;};
    vector<Item>L;
    vector<Group>G;
    int q=0,q1=0;
    Point x{};
    void build(const P&p,int begin,int end){
        for(int k=begin;k<end;k++){
            auto Z=expand(p,k);
            T.insert(T.end(),Z.begin(),Z.end());
        }
    }
    void prepare(int q0,const Point&v,bool separate){
        q=q0;q1=q*7;x=v;G.clear();L.clear();
        map<array<int,3>,vector<Item>> A;
        int psi[2]={root(q1,3),root(q1,5)};
        for(int i=0;i<int(T.size());i++){
            auto&t=T[i];
            Item w{i,t.sign,t.k,{}};
            array<int,3>key{};
            key[2]=separate?t.k:int(t.k!=0);
            for(int j=0;j<2;j++){
                int a=t.eval(x[j],psi[j],q1);
                key[j]=a%q;w.d[j]=a/q;
            }
            A[key].push_back(w);
        }
        for(auto&[p,z]:A){
            int n=0,j=int(L.size());
            for(auto&t:z){n+=t.coef;L.push_back(t);}
            assert(!n);
            G.push_back({j,int(L.size())});
        }
        sort(G.begin(),G.end(),[](Group a,Group b){return a.j-a.i<b.j-b.i;});
    }
    struct Option{V digit;vector<uint8_t>z;bool fixed=false;};
    bool fill(int axis,Option&o)const{
        o.z.resize(L.size());o.fixed=true;
        for(auto g:G){
            int cnt[7]{},v0=0;
            for(int j=g.i;j<g.j;j++){
                auto&w=L[j];const auto&t=T[w.pos];
                int y=mod(w.d[axis]+dot(t.phi[axis],o.digit));
                o.z[j]=uint8_t(y);
                if(j==g.i)v0=y;else if(y!=v0)o.fixed=false;
                cnt[y]+=w.coef;
            }
            for(int c:cnt)if(c)return false;
        }
        return true;
    }
    vector<Option> options(int axis)const{
        vector<Option>O;
        V r=x[axis];
        int lev=q,jfix=-1;
        for(int k=0;k<5;k++){
            int d=gcd(q,r[k]);
            if(d<lev)lev=d,jfix=k;
        }
        assert(r[5]%lev==0);
        int sum=7*r[5]-accumulate(r.begin(),r.begin()+5,0);
        assert(sum%q==0);
        int target=mod(sum/q);
        V d{};
        function<void(int,int,bool)>rec=[&](int i,int s,bool on){
            if(i==5){
                if(mod(s)!=target)return;
                for(int c=0;c<=(on?6:0);c++){
                    d[5]=c;Option z{d,{},false};
                    if(fill(axis,z))O.push_back(std::move(z));
                }
                return;
            }
            for(int a=0;a<=(i==jfix?0:on?6:1);a++){
                d[i]=a;rec(i+1,s+a,on||a);
            }
        };
        rec(0,0,jfix>=0);return O;
    }
    bool join(const Option&u,const Option&v)const{
        int cnt[49]{};
        for(auto g:G){
            for(int j=g.i;j<g.j;j++)cnt[7*u.z[j]+v.z[j]]+=L[j].coef;
            for(int j=g.i;j<g.j;j++)if(cnt[7*u.z[j]+v.z[j]])return false;
        }
        return true;
    }
    bool direct(const V&du,const V&dv)const{
        int cnt[49]{};
        for(auto g:G){
            for(int j=g.i;j<g.j;j++){
                auto&w=L[j];const auto&t=T[w.pos];
                int a=mod(w.d[0]+dot(t.phi[0],du));
                int b=mod(w.d[1]+dot(t.phi[1],dv));
                cnt[7*a+b]+=w.coef;
            }
            for(int a:cnt)if(a)return false;
        }
        return true;
    }
    Point lift(const Option&u,const Option&v)const{
        Point a=x;
        for(int j=0;j<6;j++)a[0][j]+=q*u.digit[j],a[1][j]+=q*v.digit[j];
        return a;
    }
};
// On the top digit plane, projected sums must vanish for every character
// nontrivial along all three edge directions.
int allowed(const int*H){
    int rv=3;
    for(int t=0;t<8;t++){
        int a=t==7?0:1,b=t==7?1:t;
        int v[7]{};
        for(int j=0;j<49;j++)v[(a*(j/7)+b*(j%7))%7]+=H[j];
        if(!any_of(v,v+7,[](int a){return a;}))continue;
        for(int i=0;i<2;i++){
            int k=i?3:1;
            if((a+k*b)%7&&(a+2*k*b)%7&&(a+4*k*b)%7)rv&=~(1<<i);
        }
    }
    return rv;
}
bool compatible(const vector<CRow>&G,const V&x,int q,int rho){
    int m=q*16807,z=root(m,rho);
    vector<V>A={{1,1,1,1,1,-7}};
    for(auto&w:G){
        V v{};
        for(int l=0;l<6;l++)v[l]=mod(w[l]+I(z)*w[l+6],m);
        A.push_back(v);
    }
    int k=0;
    while(m>1){
        int i=k,j=0;
        for(;i<int(A.size());i++){
            j=0;while(j<6&&A[i][j]%7==0)j++;
            if(j<6)break;
        }
        if(i==int(A.size())){
            for(int t=k;t<int(A.size());t++)for(int&c:A[t])c/=7;
            m/=7;continue;
        }
        swap(A[k],A[i]);
        auto&r=A[k];
        if(dot(r,x)%min(m,q))return false;
        for(int t=k+1;t<int(A.size());t++){
            int a=A[t][j];auto&v=A[t];
            for(int l=0;l<6;l++)v[l]=(I(v[l])*r[j]-I(r[l])*a)%m;
        }
        k++;
    }
    return true;
}
struct FirstOrder:Step{
    vector<CRow> rows;
    vector<int>z;
    bool test(const Option&u,const Option&v,const Point&y){
        int flag=3;
        z.resize(L.size());int hist[49]{};bool nz=false;
        for(auto g:G){
            bool used=false;
            for(int k=g.i;k<g.j;k++){
                auto&w=L[k];
                z[k]=7*u.z[k]+v.z[k];
                if(w.kind==1){hist[z[k]]+=w.coef;used=true;}
            }
            if(!used)continue;
            if(any_of(hist,hist+49,[](int x){return x;})){
                flag&=allowed(hist);
                if(!flag)return false;
                nz=true;
                fill_n(hist,49,0);
            }
        }
        assert(!nz);
        rows.clear();
        CRow H[49]{};bool taken[49]{};
        for(auto g:G){
            int ct=0;
            for(int k=g.i;k<g.j;k++){
                auto&w=L[k];auto&t=T[w.pos];
                auto&r=H[z[k]];
                if(!taken[z[k]])ct++,taken[z[k]]=true;
                for(int i=0;i<6;i++){
                    r[i]+=t.a[i]*t.sign;r[i+6]+=t.b[i]*t.sign;
                }
            }
            CRow base{};if(ct==49)base=H[0];
            for(int k=g.i;k<g.j;k++)if(taken[z[k]]){
                auto&r=H[z[k]];
                if(r!=base){
                    CRow h;
                    for(int l=0;l<12;l++)h[l]=r[l]-base[l];
                    rows.push_back(h);
                }
                r={};taken[z[k]]=false;
            }
        }
        return ::compatible(rows,y[0],q1,3)&&::compatible(rows,y[1],q1,5);
    }
};
