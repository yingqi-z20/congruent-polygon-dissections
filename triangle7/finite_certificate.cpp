// Integer and finite-field checks for finite.md. Read work list from
// finite_certificate.py. No numerical approximations or graphics.
#ifdef NDEBUG
#error Keep assertions enabled.
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <unordered_set>
#include <vector>
using namespace std;
using I=int64_t;
using V=vector<int>;

bool prime(int a){
    if(a<2)return false;
    for(I i=2;i*i<=a;i++)if(a%i==0)return false;
    return true;
}
// Value of the determinant of B on a given cycle modulo an auxiliary prime.
// Retain only residues consistent with a product of the allowed prime powers.
struct Norm{
    int d,l;
    vector<V>powers;
    unordered_set<int>ok;
    void init(int n,int seed){
        d=n;assert(d>=4&&d<=1000);
        l=seed/d*d+1;
        while(!prime(l))l+=d;
        assert(l<200000000);
        V row;
        for(int i=2;;i++){
            assert(i<l);
            int k=(l-1)/d;
            I a=i,v=1;
            while(k){if(k&1)v=v*a%l;k>>=1;a=a*a%l;}
            row={1};
            while(int(row.size())<=d&&row.back()*v%l!=1)
                row.push_back(int(row.back()*v%l));
            if(int(row.size())==d)break;
        }
        assert(I(row.back())*row[1]%l==1);
        powers.resize(d);
        for(int x=0;x<d;x++){
            powers[x].resize(d);
            for(int j=0;j<d;j++)powers[x][j]=row[x*j%d];
        }
        I v=1;
        for(int i=1;i<=2*d;i++){
            v=v*7%l;
            ok.insert(int(v));ok.insert(l-int(v));
        }
    }
    bool possible(const V&x,const V&w,bool allow_two)const{
        I p=1;
        for(int j=0;j<d;j++){
            I a=0;
            for(int i=0;i<int(x.size());i++)a+=I(w[i])*powers[x[i]][j];
            p=p*(a%l)%l;
        }
        for(int i=0;i<=(allow_two?3*d:0);i++){
            if(ok.count(int(p)))return true;
            p=(p+(p%2)*l)/2;
        }
        return false;
    }
};

struct Counts{
    I generated=0,width=0,products=0;
    void print(int s){
        cerr<<"s="<<s<<" generated "<<generated<<", after width "<<width
            <<", products "<<products<<", time "
            <<double(clock())/CLOCKS_PER_SEC<<" s\n";
    }
};

inline void order2(int&a,int&b){
    int x=min(a,b),y=max(a,b);a=x;b=y;
}
// Given residues 0,a,b,c,e on a cycle of length d, the shortest containing
// arc has length d minus the largest successive gap, including the wrap.
inline int span(int d,int a,int b,int c,int e){
    order2(a,b);order2(c,e);order2(a,c);order2(b,e);order2(b,c);
    return d-max(max(a,d-e),max(b-a,max(c-b,e-c)));
}

struct Verify{
    int d,s;
    V x,w;
    Norm M,N;
    Counts&cnt;
    vector<V>weights;
    V table;
    Verify(Counts&r):cnt(r){}
    void check(){
        cnt.products++;
        bool two=s==3&&count_if(w.begin(),w.end(),[](int a){return a%2!=0;})>1;
        if(M.possible(x,w,two)){
            if(N.powers.empty())N.init(d,150000000);
            if(N.possible(x,w,two)){
                Norm last;last.init(d,180000000);
                if(!last.possible(x,w,two))return;
                cerr<<"unexpected survivor "<<s<<" "<<d<<" ";
                for(int j=0;j<int(x.size());j++)cerr<<x[j]<<"^"<<w[j]<<" ";
                cerr<<"\n";abort();
            }
        }
    }
    // The quotient test uses s=0 (support up to five).  The s=3 test
    // permits 2 in the denominator as well as 7.  In both cases, label
    // even positions first.  Translate the first to 0.  The next
    // position can always be minimized under the remaining stabilizer.
    int ne=0;
    void rec(int i,const V&units){
        if(i==int(x.size())){
            int g=d;for(int a:x)g=gcd(g,a);
            if(g!=1)return;
            cnt.generated++;cnt.width++;check();
            return;
        }
        for(int t=i>=ne;t<d;t+=2){
            if(find(x.begin(),x.begin()+i,t)!=x.begin()+i)continue;
            if(any_of(units.begin(),units.end(),[&](int a){return a*t%d<t;}))continue;
            V U;
            for(int a:units)if(a*t%d==t)U.push_back(a);
            x[i]=t;rec(i+1,U);
        }
    }
    void small(){
        const vector<V>E={{4},{3,1},{2,2},{2,1,1},{1,1,1,1}},O={{3},{2,1},{1,1,1}};
        V units;for(int a=1;a<d;a++)if(gcd(d,a)==1)units.push_back(a);
        for(auto&e:E)for(auto&o:O){
            int n=int(e.size()+o.size());
            if(s==0?n>5:n!=s)continue;
            w=e;ne=int(e.size());w.insert(w.end(),o.begin(),o.end());
            x.assign(n,0);rec(1,units);
        }
    }

    void generate_weights(int i,int left){
        if(i==s){
            if(!left)weights.push_back(w);
            return;
        }
        for(int a=1;a<=left;a++){
            w[i]=a;generate_weights(i+1,left-a);
        }
    }

    void kept(){
        cnt.width++;
        for(auto&v:weights){
            int y=0;
            for(int j=0;j<s;j++)y+=x[j]%2?v[j]:-v[j];
            if(abs(y)!=1)continue;
            w=v;check();
        }
    }

    // Each tested multiplier gives a bound for the full nullity.  An
    // even multiplier also bounds twice the nullity on the half-cycle.
    // The excluded multipliers of orders one and two are never used.
    bool width(int g,int a,int b,int c)const{
        int u=d,v=d;
        int bound=(s==4?446:862)*d;
        const int*A=table.data()+a*d,*B=table.data()+b*d,*C=table.data()+c*d;
        const int*G=table.data()+g*d;
        for(int k=1;2*k<d;k++){
            int r=span(d,G[k],A[k],B[k],C[k]);
            u=min(u,r);if(!(k%2))v=min(v,r);
            if((2*u+v)*1000<=bound)return false;
        }
        return true;
    }

    // If no difference is a unit, still normalize an odd difference to
    // its gcd with d.  Enumerate the remaining positions in sorted order.
    void nonunit(int g,int low){
        if(int(x.size())==s){
            int r=d;for(int a:x)r=gcd(r,a);
            if(r!=1)return;
            cnt.generated++;
            if(width(g,x[2],x[3],s==5?x[4]:0))kept();
            return;
        }
        for(int j=low;j<d;j++){
            if(j==g||any_of(x.begin(),x.end(),[&](int y){return gcd(j-y,d)==1;}))continue;
            x.push_back(j);nonunit(g,j+1);x.pop_back();
        }
    }
    void large(){
        w.resize(s);generate_weights(0,7);
        table.resize(d*d);
        for(int i=0;i<d;i++)for(int j=0;j<d;j++)table[i*d+j]=i*j%d;
        // A unit difference moves to 0,1.  Replacing every y by 1-y
        // exchanges these two marks and reverses the other positions.
        for(int a=2;a<d;a++)for(int b=a+1;b<d;b++)
        for(int c=s==4?0:b+1;c<(s==4?1:d);c++){
            if(a+(s==4?b:c)>d+1)continue;
            cnt.generated++;
            if(width(1,a,b,c)){
                x={0,1,a,b};if(s==5)x.push_back(c);kept();
            }
        }
        for(int g=3;g<d;g+=2)if(d%g==0){
            x={0,g};nonunit(g,1);
        }
    }
    void run(int size,int cycle){
        s=size;d=cycle;
        assert((s==0||s==3||s==4||s==5)&&d%2==0);
        M.init(d,100000000);
        if(s<=3)small();else large();
    }
};
int main(){
    int s,d;
    map<int,Counts>stats;
    map<int,int>count;
    while(cin>>s>>d){
        Verify(stats[s]).run(s,d);
        count[s]++;
    }
    for(auto&[k,v]:stats)v.print(k);
    assert(cin.eof()&&count[0]==14&&count[3]==188&&count[4]==16&&count[5]==20);
    cout<<"Checked "<<count[0]<<" quotient cycles, "
        <<count[3]<<" three-point, "<<count[4]<<" four-point and "
        <<count[5]<<" five-point cycles.\n";
}
