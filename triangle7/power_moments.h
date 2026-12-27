#pragma once
#include "power_data.h"
// Rational vector spaces of linear and quadratic polynomials.
// Primitive rows and cross products suffice, no rounding is involved.
using Wide=__int128_t;
template<int n>using Row=array<I,n>;
struct TooWide {};
I narrow(Wide a){
    if(a<=-(Wide(1)<<62)||a>=(Wide(1)<<62))throw TooWide{};
    return I(a);
}
Wide gcd_w(Wide a,Wide b){
    if(b<0)b=-b;
    while(b){Wide k=a%b;a=b;b=k;}
    return a;
}
template<int n>struct Basis{
    array<Row<n>,n>B{};
    int rank=0;
    bool reduce(Row<n> v,bool insert){
        for(int j=0;j<n;j++){
            if(!v[j])continue;
            const auto&r=B[j];
            if(!r[j]){
                if(insert){
                    I d=0;
                    for(int k=j;k<n;k++)d=gcd(d,v[k]);
                    if(v[j]<0)d=-d;
                    for(int k=j;k<n;k++)B[j][k]=v[k]/d;
                    rank++;
                }
                return false;
            }
            I a=r[j],b=v[j];
            I g=gcd(a,b);a/=g;b/=g;
            array<Wide,n> tmp;
            Wide d=0;
            for(int k=j+1;k<n;k++){
                Wide z=Wide(a)*v[k]-Wide(b)*r[k];
                tmp[k]=z;
                if(d!=1)d=gcd_w(d,z);
            }
            if(!d)return true;
            for(int k=j+1;k<n;k++)v[k]=narrow(d==1?tmp[k]:tmp[k]/d);
        }
        return true;
    }
    bool has(const Row<n>&v){return reduce(v,false);}
    void add(const Row<n>&v){reduce(v,true);}
};
using Lin=Row<11>;
using Quad=Row<66>;
Quad square(const Lin&u){
    Quad v;
    for(int j=0,l=0;j<11;j++)for(int k=j;k<11;k++)v[l++]=narrow(Wide(u[j])*u[k]);
    return v;
}
Quad coordinate_product(const Lin&u,int i){
    Quad v;
    for(int j=0,l=0;j<11;j++)for(int k=j;k<11;k++)
        v[l++]=(j==i?u[k]:0)+(k==i?u[j]:0);
    return v;
}
struct PairRow{Lin a{},b{};};
PairRow form(initializer_list<array<int,3>>items){
    PairRow z;
    for(auto t:items){
        int i=t[0],s=t[1],k=mod(t[2],6);
        if(i<2)continue;
        int j=2*i-4;
        z.a[j]+=s*ra[k];z.a[j+1]-=s*rb[k];
        z.b[j]+=s*rb[k];z.b[j+1]+=s*(ra[k]+rb[k]);
    }
    return z;
}
struct Rules{
    vector<PairRow>F;
    vector<array<int,2>>bad;
    int id(PairRow u){
        for(int i=0;i<int(F.size());i++)if(F[i].a==u.a&&F[i].b==u.b)return i;
        F.push_back(u);return int(F.size())-1;
    }
    void init(P p){
        for(int i=0;i<7;i++)for(int j=0;j<i;j++)if(p[i]==p[j]){
            int k=id(form({{i,1,0},{j,-1,0}}));bad.push_back({k,k});
        }
        for(int i=0;i<7;i++)for(int j=0;j<7;j++)for(int k=0;k<7;k++){
            if(p[i]!=0||p[j]!=2||p[k]!=4)continue;
            vector<int> q;
            for(int h=0;h<7;h++)if(h!=i&&h!=j&&h!=k)q.push_back(h);
            int a=q.front();
            for(int b:q)if(mod(p[a]-p[b],6)==3){
                vector<int>d;for(int h:q)if(h!=a&&h!=b)d.push_back(h);
                int u=d[0],v=d[1];
                assert(mod(p[u]-p[v],6)==3);
                int L=id(form({{i,1,0},{j,1,2},{k,1,4}}));
                int C=id(form({{a,1,0},{b,1,0},{u,-1,0},{v,-1,0}}));
                int J=id(form({{a,1,0},{b,-1,0},{u,-1,p[a]-p[u]},{v,1,p[a]-p[u]}}));
                int O=id(form({{i,2,0},{j,2,0},{k,2,0},{a,-3,0},{b,-3,0}}));
                bad.push_back({L,C});bad.push_back({L,J});bad.push_back({C,O});
            }
        }
    }
    bool excludes(Basis<11>&A){
        vector<bool>hit;
        for(auto&w:F)hit.push_back(A.has(w.a)&&A.has(w.b));
        for(auto z:bad)if(hit[z[0]]&&hit[z[1]])return true;
        Lin m{};m[10]=1;
        return A.has(m);
    }
    bool close(Basis<11>&A,Basis<66>&B){
        array<bool,11>used{};
        for(;;){
            if(excludes(A))return true;
            for(int i=0;i<11;i++)if(A.B[i][i]&&!used[i]){
                used[i]=true;
                for(int j=0;j<11;j++)B.add(coordinate_product(A.B[i],j));
            }
            int rank=A.rank;
            for(auto&[a,b]:F){
                Lin c;for(int j=0;j<11;j++)c[j]=a[j]+b[j];
                auto u=square(a),v=square(b),w=square(c);
                Quad t;
                for(int j=0;j<66;j++)t[j]=u[j]+v[j]+w[j];
                if(B.has(t)){A.add(a);A.add(b);}
                else{
                    if(B.has(u))A.add(a);
                    if(B.has(v))A.add(b);
                    if(B.has(w))A.add(c);
                }
            }
            if(rank==A.rank)return false;
        }
    }
};
// Each stored height is multiplied by 7 to eliminate c.
// Source term in odd row carries the extra height -m.
struct Weighted{
    Lin v{};
    Quad w{};
    void set(const Term&t,int k){
        for(int j=0;j<5;j++){
            int a=t.a[j]*7+t.a[5],b=t.b[j]*7+t.b[5];
            int u=ra[k]*a-rb[k]*b;
            int d=ra[k]*b+rb[k]*(a+b);
            v[2*j]=d;v[2*j+1]=u+d;
        }
        if(t.k!=0&&((t.k-1+k)&1))v[10]=-7;
        w=square(v);
        for(auto&a:v)a*=t.sign;
        for(auto&a:w)a*=t.sign;
    }
};
using Key=vector<uint16_t>;
struct KeyHash{
    size_t operator()(const Key&k)const{
        size_t a=1469598103934665603ull;
        for(auto v:k){a^=v;a*=1099511628211ull;}
        return a;
    }
};
struct Cell{
    int x=0,y=0,type=0,total=0,mass=0;
    int ref[3]={-1,-1,-1};
    vector<int>terms;
};
struct Moments{
    Rules rules;
    vector<array<Weighted,6>>weight;
    unordered_map<Key,bool,KeyHash>cache;
    vector<Cell>cells;
    long long tests=0,miss=0,overflows=0;
    void init(P p,const vector<Term>&T){
        rules.init(p);
        weight.resize(T.size());
        for(int j=0;j<int(T.size());j++)for(int k=0;k<(T[j].k?6:1);k++)
            weight[j][k].set(T[j],k);
    }
    Key group(const vector<Term>&T,const Point&v,int q,int slope){
        cells.clear();
        int r=root(q,3),s=root(q,5);
        unordered_map<int,int> index;
        Key key;key.reserve(T.size()+32);
        for(int j=0;j<int(T.size());j++){
            auto&t=T[j];int k=t.k!=0;
            int a=t.eval(v[0],r,q),b=t.eval(v[1],s,q);
            int h=(k*q+a)*q+b;
            auto [pos,added]=index.emplace(h,int(cells.size()));
            if(added){
                Cell c;c.x=a;c.y=b;c.type=k;
                cells.push_back(std::move(c));
            }
            Cell&c=cells[pos->second];
            c.mass+=abs(t.sign);c.total+=t.sign;c.terms.push_back(j);
            assert(pos->second<65534);
            key.push_back(uint16_t(pos->second));
        }
        for(auto&c:cells)assert(c.total==0);
        if(!slope)return key;
        // Relative eigen-coordinate scale on the highest base-7 digit.
        // On rotating a term by r, the slope for delta_x = s delta_y
        // is multiplied by 5/3 = 4 modulo 7.
        int h=q/7;
        for(int d=0;d<3;d++){
            struct Line{int a[7]{},n=0;};
            unordered_map<int,Line>L;
            for(int j=0;j<int(cells.size());j++){
                auto&c=cells[j];
                if(!c.type&&d)continue;
                int e=mod(c.x/h-slope*(c.y/h));
                int b=((c.type*h+c.x%h)*h+c.y%h)*7+e;
                Line&z=L[b];
                assert(z.n<7);z.a[z.n++]=j;
            }
            for(auto&[b,z]:L)if(z.n==7)
                for(int j:z.a)cells[j].ref[d]=z.a[0];
            key.push_back(65535);
            for(int j=0;j<int(cells.size());j++)if(cells[j].ref[d]>=0){
                key.push_back(uint16_t(j));
                key.push_back(uint16_t(cells[j].ref[d]));
            }
            slope=slope*4%7;
        }
        return key;
    }
    template<int n> void load(Basis<n>&B,bool lower){
        for(int j=0;j<int(cells.size());j++){
            auto&c=cells[j];
            if(lower&&c.mass>=14)continue;
            for(int k=0;k<(c.type?6:1);k++){
                int h=c.ref[k%3];
                if(h==j)continue;
                Row<n> u{};
                auto acc=[&](const Cell&t,int sign){
                    for(int i:t.terms){
                        auto&w=weight[i][k];
                        if constexpr(n==11){
                            for(int l=0;l<11;l++)u[l]+=sign*w.v[l];
                        }else{
                            for(int l=0;l<66;l++)u[l]+=sign*w.w[l];
                        }
                    }
                };
                acc(c,1);if(h>=0)acc(cells[h],-1);
                B.add(u);
            }
        }
    }
    bool reject(const vector<Term>&T,const Point&v,int q,int slope){
        auto key=group(T,v,q,slope);
        auto pos=cache.find(key);
        if(pos!=cache.end())return pos->second;
        tests++;
        bool excluded=false;
        try{
        Basis<11>A;
        load(A,slope==0);
        excluded=rules.excludes(A);
        if(!excluded){
            Basis<66>B;
            load(B,slope==0);
            excluded=rules.close(A,B);
        }
        }catch(const TooWide&){excluded=false;overflows++;}
        if(!excluded)miss++;
        cache.emplace(std::move(key),excluded);
        return excluded;
    }
};
