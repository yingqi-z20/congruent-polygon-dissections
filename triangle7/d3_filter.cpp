// Finite linear reduction in d3.md. C++17 and signed 128-bit intermediates.
// Pipe stdout to d3_certificate.py from this directory.
#ifdef NDEBUG
#error Keep assertions enabled
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cmath>
#include <iostream>
#include <ctime>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using V=array<int,3>;
using P=array<int,7>;
using I=int64_t;
using W=array<I,9>;
vector<pair<P,W>> residual;
const V all[6]={{0,1,2},{1,2,0},{2,0,1},{0,2,1},{2,1,0},{1,0,2}};
int cmp[6][6];
const V H={0,1,-1};
const array<int,6> types[2]={{3,1,1,2,0,0},{1,2,2,0,1,1}};
int inv[11];
int mod(int x,int m=5){int v=x%m;return v<0?v+m:v;}
// Enumerate corners and nonzero projective residues in nine variables.
// The first two entries of each of t3,...,t6 come before L in W.
struct Case {
    int id;
    P p{};
    V t[7]{};
    int choose=0,lin=0,passed=0;
    long long total=0;
    bool test(int a,int b){
        constexpr int pow5[]={1,3,9,5,4};
        int A[6][7]={};
        for(int h=0;h<6;h++){
            A[h][6]=1;
            for(int j=0;j<7;j++){
                int k=cmp[h][p[j]];
                A[h][k]+=pow5[(a*t[j][all[h][0]]+b*t[j][all[h][1]])%5];
            }
            for(int&x:A[h])x%=11;
        }
        int r=0;
        for(int j=0;j<7&&r<6;j++){
            int k=r;
            while(k<6&&!A[k][j])k++;
            if(k==6)continue;
            if(k!=r)swap(A[k],A[r]);
            int u=inv[A[r][j]];
            for(k=r+1;k<6;k++){
                int x=A[k][j]*u%11;
                for(int i=j+1;i<7;i++)A[k][i]=mod(A[k][i]-x*A[r][i],11);
            }
            r++;
        }
        return r<6;
    }
    void finish(){
        int s=0,k=0;
        for(int j=0;j<7;j++){
            s+=t[j][1]-t[j][2];
            for(int i=1;i<3;i++)k+=H[i]*H[all[p[j]][i]]*t[j][i];
        }
        total++;
        if(s%5||k%5)return;
        lin++;
        if(!test(1,2)||!test(2,4)||!test(1,0)||!test(2,0)||!test(3,0)||!test(4,0))return;
        passed++;
        W x{};
        for(int j=3;j<7;j++){
            x[2*j-6]=t[j][0];
            x[2*j-5]=t[j][1];
        }
        x[8]=t[0][0];
        residual.emplace_back(p,x);
    }
    void fill(int j,bool active){
        if(j==7){if(active)finish();return;}
        for(int x=0;x<=(active?4:1);x++)for(int y=0;y<=(active||x?4:1);y++){
            t[j]={x,y,mod(t[0][0]-x-y)};
            fill(j+1,active||x||y);
        }
    }
    void go(int i){
        id=i;
        for(int a=0;a<6;a++)for(int b=0;b<6;b++)for(int c=0;c<6;c++){
            int mirror[6]={0,2,1,3,5,4};
            if(V{a,b,c}>V{mirror[a],mirror[c],mirror[b]})continue;
            auto counts=types[id];
            if(--counts[a]<0||--counts[b]<0||--counts[c]<0)continue;
            choose++;
            p={a,b,c};
            int k=3;
            for(int u=0;u<6;u++)while(counts[u]-->0)p[k++]=u;
            for(int L:{1,0}){
                for(int l=0;l<3;l++)t[l][l]=L;
                fill(3,L);
            }
        }
        cerr<<"type "<<id<<" corners "<<choose<<" total "<<total<<" lin "<<lin<<" remain "<<passed<<" time "<<double(clock())/CLOCKS_PER_SEC<<"\n";
    }
};
#include <functional>
#include <map>
#include <string>
#include <tuple>
using Wide=__int128_t;
using S=array<W,2>;
using Rows=array<W,9>;
I narrow(Wide v){assert(v<Wide(1)<<61&&v>-(Wide(1)<<61));return I(v);}
W unit(int i){W v{};if(i>=0)v[i]=1;return v;}
const W U=unit(8);
W operator+(W v,const W&b){for(int i=0;i<9;i++)v[i]=narrow(Wide(v[i])+b[i]);return v;}
W operator-(W v,const W&b){for(int i=0;i<9;i++)v[i]=narrow(Wide(v[i])-b[i]);return v;}
W operator*(W v,I a){for(auto&x:v)x=narrow(Wide(x)*a);return v;}
W row(int j,int i){
    if(j<3)return unit(j==i?8:-1);
    if(i<2)return unit(2*j-6+i);
    return U-unit(2*j-6)-unit(2*j-5);
}
int val(const W&v,const W&x){
    Wide a=0;for(int j=0;j<9;j++)a+=Wide(v[j])*x[j];return mod(int(a%5));
}
W norm(W v){
    I g=0;for(auto a:v)g=gcd(g,a);
    if(!g)return v;
    for(auto a:v)if(a){if(a<0)g=-g;break;}
    for(auto&a:v)a/=g;
    return v;
}
// Rational row reduction, with an additional necessary check modulo five.
struct System{
    Rows A{};
    int rank=0;
    W reduce(W v)const{
        for(int j=0;j<9;j++)if(v[j]&&A[j][j])v=norm(v*A[j][j]-A[j]*v[j]);
        return v;
    }
    bool add(W v,const W&x){
        v=norm(reduce(v));
        int j=0;while(j<9&&!v[j])j++;
        if(j==9)return true;
        if(j==8||val(v,x))return false;
        for(int k=0;k<9;k++)if(A[k][j])A[k]=norm(A[k]*v[j]-v*A[k][j]);
        A[j]=v;rank++;
        return true;
    }
    bool positive(W v)const{
        for(int j=0;j<9;j++)if(v[j]&&A[j][j])v=v*A[j][j]-A[j]*v[j];
        for(int i=0;i<8;i++)if(v[i])return true;
        return v[8]>=0;
    }
};
struct Term2{W v,w; int k;};
// Full determinant and a determinant omitting the identity column.
struct Check{
    P p{};
    vector<Term2> polys[2];
    W l1{},l2{};
    void init(){
        for(int j=0;j<7;j++){
            l1=l1+row(j,1)-row(j,2);
            for(int i=1;i<3;i++)l2=l2+row(j,i)*(H[i]*H[all[p[j]][i]]);
        }
        for(int k=0;k<2;k++){
            map<S,int>T;
            function<void(int,int,S,int)>rec=[&](int h,int mask,S v,int c){
                if(h==6){T[v]+=c;return;}
                for(int i=0;i<8;i++){
                    int a=i<7?cmp[h][p[i]]:6;
                    if(a==(k?0:6)||mask>>a&1)continue;
                    S z=v;
                    if(i<7)for(int b=0;b<2;b++)z[b]=z[b]+row(i,all[h][b]);
                    rec(h+1,mask|(1<<a),z,__builtin_parity((unsigned)mask>>a)?-c:c);
                }
            };
            rec(0,0,S{},1);
            for(auto&[t,b]:T)if(b)polys[k].push_back({t[0],t[1],b});
        }
    }
    bool bad(const System&A)const{
        for(int j=3;j<7;j++){
            for(int i=0;i<3;i++)if(!A.positive(row(j,i)))return true;
            for(int k=0;k<j;k++)if(p[j]==p[k]){
                if(A.reduce(row(j,0)-row(k,0))==W{}&&A.reduce(row(j,1)-row(k,1))==W{})return true;
            }
        }
        return false;
    }
};
using F=map<W,int>;
using G=map<S,int>;
// Signed determinant or the three augmented minors of the unsigned block.
struct Projection:Check{
    vector<pair<W,int>> shortT[4];
    void make(){
        init();
        for(int k=0;k<4;k++){
            F T;
            function<void(int,int,W,int)>rec=[&](int h,int mask,W v,int c){
                if(h==3){T[v]+=c;return;}
                for(int j=0;j<8;j++){
                    int a=j<7?all[p[j]][h]:3;
                    if(a==3-k||mask>>a&1)continue;
                    W z=v;
                    if(j<7)z=z+row(j,h);
                    bool minus=__builtin_parity((unsigned)mask>>a);
                    if(!k&&p[j]>=3)minus=!minus;
                    rec(h+1,mask|(1<<a),z,minus?-c:c);
                }
            };
            rec(0,0,W{},1);
            for(auto&[v,c]:T)if(c)shortT[k].emplace_back(v,c);
        }
    }
    template<class Fn>bool solve(const W&x,Fn callback){
        System A;
        if(!A.add(l1,x)||!A.add(l2,x))return false;
        for(auto&terms:polys){
            int count[25]{};
            S lin[25]{};
            for(auto&t:terms){
                int i=val(t.v,x)*5+val(t.w,x);
                count[i]+=t.k;
                for(int j=0;j<9;j++){
                    lin[i][0][j]+=t.v[j]*t.k;lin[i][1][j]+=t.w[j]*t.k;
                }
            }
            for(int i=0;i<25;i++){
                if(count[i])return false;
                for(auto&v:lin[i])if(!A.add(v,x))return false;
            }
            if(bad(A))return false;
        }
        for(int mode:{0,1}){
            System B=A;
            bool ok=true;
            for(int k=mode;k<=(mode?3:0);k++){
                int count[5]{};W v[5]{};
                for(auto&[w,c]:shortT[k]){
                    int i=val(w,x);
                    count[i]+=c;v[i]=v[i]+w*c;
                }
                for(int i=0;i<5;i++)if(count[i]||!B.add(v[i],x))ok=false;
                if(!ok)break;
            }
            if(ok&&!bad(B)){
                callback(mode,B);
            }
        }
        return true;
    }
};
struct Solve:Projection{
    int mode=0;
    W x{};
    set<Rows> visited;
    vector<System> solved;
    int64_t calls=0,first=0,second=0,kept=0;
    vector< vector<Term2> >groups;
    void prepare(){
        groups.clear();
        for(int k=mode;k<=(mode?3:0);k++){
            vector<Term2>Z[5];
            for(auto&[v,c]:shortT[k])Z[val(v,x)].push_back({v,W{},c});
            for(auto&g:Z)if(g.size())groups.push_back(std::move(g));
        }
        for(auto&T:polys){
            vector<Term2>Z[25];
            for(auto&t:T)Z[5*val(t.v,x)+val(t.w,x)].push_back(t);
            for(auto&g:Z)if(g.size())groups.push_back(std::move(g));
        }
        sort(groups.begin(),groups.end(),[](auto&u,auto&v){return u.size()<v.size();});
    }
    bool close(System&A){
        for(;;){
            int r=A.rank;
            for(int j=0;j<8;j++){
                if(!A.A[j][j])continue;
                W w=A.A[j];
                for(int sign:{1,-1}){
                    Wide m=sign*w[8];
                    for(int k=0;k<4;k++)m+=min({I(0),sign*w[2*k],sign*w[2*k+1]});
                    if(m>0)return false;
                    if(m==0){
                        for(int k=0;k<4;k++){
                            I t[3]={sign*w[2*k],sign*w[2*k+1],I(0)};
                            for(int i=0;i<3;i++)
                                if(t[i]>min({t[0],t[1],t[2]})&&!A.add(row(3+k,i),x))return false;
                        }
                    }
                }
            }
            if(r==A.rank)return !bad(A);
        }
    }
    bool covered(const System&A){
        for(auto&B:solved)if(A.rank>=B.rank){
            bool sub=true;
            for(int j=0;j<8;j++)if(B.A[j][j]&&A.reduce(B.A[j])!=W{}){
                sub=false;break;
            }
            if(sub)return true;
        }
        return false;
    }
    // A remaining positive term must match at least one negative term.
    // Reduce all terms with the same common multiple of the pivot denominators.
    void rec(System A){
        calls++;
        if(!close(A))return;
        if(!visited.insert(A.A).second)return;
        if(covered(A))return;
        first++;
        I m=1;for(int j=0;j<8;j++)if(A.A[j][j])m=narrow(Wide(m/gcd(m,A.A[j][j]))*A.A[j][j]);
        auto red=[&](W v){
            W z=v*m;
            for(int j=0;j<8;j++)if(v[j]&&A.A[j][j])z=z-A.A[j]*(narrow(Wide(v[j])*(m/A.A[j][j])));
            return z;
        };
        for(auto&g:groups){
            G t;
            for(auto&a:g){
                S v{red(a.v),red(a.w)};
                t[v]+=a.k;
            }
            vector<S>pos,neg;
            for(auto&[u,c]:t)if(c)(c>0?pos:neg).push_back(u);
            if(pos.empty()){assert(neg.empty());continue;}
            assert(!neg.empty());
            if(A.rank==8)return;
            if(pos.size()<neg.size())swap(pos,neg);
            for(auto&b:neg){
                System B=A;
                if(!B.add(pos[0][0]-b[0],x)||!B.add(pos[0][1]-b[1],x))continue;
                assert(B.rank>A.rank);
                rec(B);
            }
            return;
        }
        second++;
        solved.push_back(A);
    }
    void show(){
        for(auto&A:solved){
            bool good=true;
            for(auto&B:solved)if(B.rank<A.rank){
                bool sub=true;
                for(int j=0;j<8;j++)if(B.A[j][j]&&A.reduce(B.A[j])!=W{})sub=false;
                if(sub)good=false;
            }
            if(!good)continue;
            kept++;
            cout<<A.rank<<" ";
            for(int j:p)cout<<j;
            for(auto&v:A.A)for(auto t:v)cout<<" "<<t;
            cout<<"\n";
        }
        cout.flush();
    }
};
int main(){
    for(int i=1;i<11;i++)for(int j=1;j<11;j++)if(i*j%11==1)inv[i]=j;
    for(int i=0;i<6;i++)for(int j=0;j<6;j++)for(int k=0;k<6;k++){
        V v{};
        for(int d=0;d<3;d++)v[d]=all[j][all[i][d]];
        if(v==all[k])cmp[i][j]=k;
    }
    for(int i=0;i<2;i++)Case().go(i);
    assert(residual.size()==24946);
    int64_t kept=0,calls=0,first=0,second=0;
    for(size_t i=0;i<residual.size();){
        Solve proof;
        proof.p=residual[i].first;
        proof.make();
        while(i<residual.size()&&residual[i].first==proof.p){
            proof.x=residual[i++].second;
            proof.solve(proof.x,[&](int mode,const System&A){
                proof.mode=mode;
                if(proof.covered(A))return;
                proof.prepare();
                proof.visited.clear();
                proof.rec(A);
            });
        }
        proof.show();
        kept+=proof.kept;
        calls+=proof.calls;
        first+=proof.first;
        second+=proof.second;
    }
    cerr<<"Recursions "<<calls<<", new spaces "<<first
        <<", terminal "<<second<<", maximal "<<kept
        <<", "<<double(clock())/CLOCKS_PER_SEC<<"s\n";
    assert(kept==300);
    cout<<"complete\n";
}
