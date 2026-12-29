// Exact certificate reader. Usage and reduction in README.md.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <utility>
#include <vector>

using namespace std;
#include "shapes.hpp"
#include "three.hpp"
shapes::List shapeTests("00111+++--");
using Z=long long;
using Big=__int128;
using Bits=unsigned __int128;
using Vec=array<int,7>;    // lambda, height gaps, s, c-s
using Point=array<int,6>;  // coefficients of shifts, vertical sign
constexpr int bound=5000000;
string key;
int nodes,pending;
Z branches,pairsChecked;
int maxCore,maxRays,maxDepth,maxCoord;
map<char,int> totals;
bool partial;
void need(bool ok) {
    if (!ok) {
        cerr<<"invalid certificate "<<key<<" at node "<<nodes<<'\n';
        exit(1);
    }
}
int readInt(int lo,int hi) {
    int a;
    need(bool(cin>>a) && lo<=a && a<=hi);
    return a;
}
Vec opposite(Vec h) {
    for (int &t:h) t=-t;
    return h;
}
template<class T> Z value(const Vec &h,const array<T,7> &v) {
    Z a=0;
    for (int i=0;i<7;++i) a+=Z(h[i])*v[i];
    return a;
}
struct Ray {
    Vec p;
    Bits tight;
};
struct Cone {
    vector<Ray> rays;
    Bits strict=0;
    int depth=0;
    array<Z,7> sample{};
    void finish() {
        need(!rays.empty() && rays.size()<=10000);
        maxRays=max(maxRays,int(rays.size()));
        maxDepth=max(maxDepth,depth);
        Bits common=strict;
        for (const auto &a:rays) {
            common&=a.tight;
            for (int i=0;i<7;++i) sample[i]+=a.p[i];
        }
        need(!common);
    }
    // Check h>=0 or h>0 on the entire half-open cone.
    bool accepts(const Vec &h,bool positive) const {
        Bits test=strict;
        for (const auto &a:rays) {
            Z v=value(h,a.p);
            if (v<0) return false;
            if (!v) test&=a.tight;
        }
        return !positive || test!=0;
    }
    // Intersect an extremal ray list with one halfspace.
    Cone clip(Vec h,bool positive) const {
        need(depth<126);
        Bits bit=Bits(1)<<depth;
        Cone next;
        next.depth=depth+1;
        next.strict=strict|(positive?bit:0);
        vector<int> pos,neg;
        vector<Z> val;
        for (const auto &a:rays) {
            int i=int(val.size());
            Z v=value(h,a.p);
            val.push_back(v);
            if (v>0) pos.push_back(i);
            if (v<0) neg.push_back(i);
            if (v>=0) next.rays.push_back({a.p,a.tight|(v?0:bit)});
        }
        for (int i:pos) for (int j:neg) {
            Bits f=rays[i].tight&rays[j].tight;
            if (__builtin_popcountll(f>>64)+__builtin_popcountll(uint64_t(f))<5) continue;
            int cnt=0;
            for (const auto &a:rays) if ((a.tight&f)==f && ++cnt>2) break;
            if (cnt!=2) continue;
            ++pairsChecked;
            array<Z,7> v;
            Z g=0;
            for (int l=0;l<7;++l) {
                v[l]=val[i]*rays[j].p[l]-val[j]*rays[i].p[l];
                g=gcd(g,v[l]);
            }
            need(g>0);
            Ray r{{},f|bit};
            for (int l=0;l<7;++l) {
                Z z=v[l]/g;
                need(0<=z && z<=bound);
                r.p[l]=int(z);
                maxCoord=max(maxCoord,r.p[l]);
            }
            next.rays.push_back(r);
        }
        next.finish();
        return next;
    }
    bool impossibleRatio() const {
        bool l=false,h=false;
        for (auto &a:rays) {
            Z s=a.p[5],z=a.p[6];
            l|=z*z<2*s*s;
            h|=z*z>2*s*s;
        }
        return !l || !h;
    }
    bool impossibleDistance() const {
        int step=count(key.begin(),key.begin()+5,'0')==1?2:1;
        for (int k:{0,2}) {
            int lower=3*bound+1,upper=0;
            for (const auto &a:rays) {
                int x=a.p[0]*step,z=a.p[6]+k*a.p[5];
                need(z>0);
                if (!x) return false;
                lower=min(lower,(z+x-1)/x);
                upper=max(upper,z/x);
            }
            if (lower<=upper) return false;
        }
        return true;
    }
    // Outer-column length test. The three vectors are simultaneous
    // upper bounds for the half-height of the neighboring column.
    bool lengthTest() const {
        int n=count(key.begin(),key.begin()+5,'0'), p=5-n, r=p*p-n*n;
        Vec s={0,0,0,0,0,1,0};
        vector<Vec> g={{1,0,0,0,0,1,0},{0,0,0,0,0,1,1},{-1,0,0,0,0,3,2}};
        for (Vec G:g) {
            Vec h{};
            for (int t=0;t<7;++t) h[t]=2*(p*s[t]-n*G[t]);
            if (!accepts(h,true)) continue;
            for (int i=0;i<5;++i) for (int j=i+1;j<5;++j) {
                Vec a=key[i]=='1'?s:G, b=key[j]=='1'?s:G;
                Vec f=h;
                for (int t=0;t<7;++t)
                    f[t]-=r*(a[t]+b[t]-int(i<t && t<=j));
                if (accepts(f,true)) return true;
            }
        }
        return false;
    }

    bool paired() const {
        vector<int> l,r;
        for (int i=0;i<5;++i) (key[i]=='0'?l:r).push_back(i);
        if (l.size()!=2 || key[5+l[0]]==key[5+l[1]]) return false;
        for (int a:r) for (int b:r) if (a<b && key[5+a]!=key[5+b]) {
            Vec h{};
            for (int i=1;i<=4;++i) h[i]=(i<=a)+(i<=b)-(i<=l[0])-(i<=l[1]);
            if (accepts(h,false) && accepts(opposite(h),false)) return true;
        }
        return false;
    }
};
// Necessary conditions in the two-column model. Atom tests must hold
// over the entire cone. A false return only means this test did not fire.
struct Tests {
    string x;
    using Form=array<int,7>;
    Form gap(int a,int b) const {
        Form u{};
        for (int i=1;i<=4;++i) u[i]=(i<=a)-(i<=b);
        return u;
    }
    Form combine(int p,Form a,int q,Form b) const {
        Form f{};
        for (int i=0;i<7;++i) f[i]=p*a[i]+q*b[i];
        return f;
    }
    bool doubleSum(const Cone &c) const {
        int k=-1,n=0;
        for(int i=0;i<5;i++) {
            if(x[i]=='0'){if(k>=0)return false;k=i;}
            else n+=x[i+5]=='+';
        }
        if(k<0||n!=2)return false;
        for(int i=0;i<5;i++)for(int j=0;j<i;j++)if(i!=k&&j!=k){
            Form h=combine(2,gap(i,k),2,gap(j,k));
            for(int l=0;l<5;l++)if(l!=i&&l!=j&&l!=k)h=combine(1,h,-1,gap(l,k));
            if(c.accepts(h,false)&&c.accepts(oppositeForm(h),false))return true;
        }
        return false;
    }
    bool wrongPitch(const Cone &c) const {
        vector<int> t,v;
        for(int i=0;i<5;++i)(x[i]=='1'?t:v).push_back(i);
        if(t.size()!=3)return false;
        Form h=gap(t[1],t[0]);
        Form f=combine(1,h,-1,gap(t[2],t[1]));
        Form g=combine(1,h,-1,gap(v[1],v[0]));
        return c.accepts(f,false)&&c.accepts(oppositeForm(f),false)&&
            (c.accepts(g,true)||c.accepts(oppositeForm(g),true));
    }
    bool parity() const {
        for (int i=1;i<5;++i)
            if ((x[i]==x[0])!=(x[5+i]==x[5])) return false;
        return true;
    }
    template<class Region> bool opposite(const Region &c) const {
        // Three terms of the same sign in one column, while the two
        // others have different x coordinates. The three cannot be
        // in arithmetic progression, including in the skew cases.
        for (char a:{'+','-'}) {
            vector<int> t,v;
            for (int i=0;i<5;++i) (x[5+i]==a?t:v).push_back(i);
            if (t.size()!=3 || x[t[0]]!=x[t[1]] || x[t[1]]!=x[t[2]] ||
                x[v[0]]==x[v[1]]) continue;
            Form h=combine(1,gap(t[1],t[0]),-1,gap(t[2],t[1]));
            if (c.accepts(h,false) && c.accepts(oppositeForm(h),false)) return true;
        }
        return false;
    }
    Form oppositeForm(Form u) const {for (auto &t:u) t=-t; return u;}
    // If both vertical projections vanish, Section 5 of 两列投影.md
    // supplies a relation from the same table. Zero W is left open.
    template<class Region> bool projection(const Region &c, int rank) const {
        vector<int> d,b,z;
        char sign=count(x.begin()+5,x.end(),'+')<3?'+':'-';
        for (int i=0;i<5;++i) if (x[5+i]==sign) d.push_back(i);
        if (x[d.front()]!=x[d.back()]) return false;
        for (int i=0;i<5;++i) if (x[5+i]!=sign)
            (x[i]==x[d.front()]?b:z).push_back(i);
        if (z.empty() || z.size()>2 || b.empty() || b.size()>2) return false;
        bool three=d.size()==2 && b.size()==1;
        auto diff=[&](const vector<int>& v) {return gap(v.back(),v.front());};
        Form u=diff(d.size()==1?z:d), l=diff(three?z:b);
        Form w=combine(1,gap(z.front(),d.front()),1,gap(z.back(),d.back()));
        if (!c.accepts(w,true)) {
            w=oppositeForm(w);
            if (!c.accepts(w,true)) return false;
        }
        using Row=array<int,4>;
        static const vector<Row> A={{0,1,1,1},{1,0,1,1},{1,1,1,1},{1,1,3,1}};
        static const vector<Row> B={{0,1,1,1},{0,1,2,1},{0,1,3,1},
                                    {1,0,1,0},{1,0,2,1},{1,0,3,0},
                                    {1,1,1,0},{1,2,1,1},{1,3,1,1},
                                    {2,1,1,0},{2,3,1,1},{3,1,1,1},
                                    {3,2,1,0},{3,4,1,1},{4,3,1,0}};
        for (auto [m,n,e,tgt]:three?A:B) for(int s:{-1,1}) {
            if ((!m || !n) && s>0) continue;
            Form v=combine(n*e,u,s*m*e,l);
            if(rank==2){
                long long d=0,t=0;
                bool same=true;
                for(auto &r:c.rays){
                    long long p=value(v,r.p),q=value(w,r.p);
                    if(!d && q){t=p;d=q;}
                    if((!q && p) || d*p!=t*q) same=false;
                }
                if(same && d && t%d==0 && abs(t/d)%2==tgt && gcd(abs(t/d),1LL*e)==1) return false;
                continue;
            }
            if (!c.accepts(combine(1,v,48,w),true) ||
                !c.accepts(combine(48,w,-1,v),true)) return false;
            // Both signs of k are allowed. Locate the first admissible
            // integer k for which the whole cone does not have v>k*w.
            int a=-24,b=25;
            while (a<b) {
                int h=a+(b-a)/2;
                if (c.accepts(combine(1,v,-(2*h+tgt),w),true)) a=h+1;
                else b=h;
            }
            for(;a<25;++a) {
                int k=2*a+tgt;
                if (gcd(abs(k),e)!=1) continue;
                if (!c.accepts(combine(k,w,-1,v),true)) return false;
                break;
            }
        }
        return true;
    }
    template<class Region> bool equalSums(const Region &c) const {
        for (int i=0;i<5;++i) {
            vector<int> e;
            for (int j=0;j<5;++j) if (j!=i) e.push_back(j);
            Form t=combine(1,gap(e[0],i),1,gap(e[3],i));
            Form j=combine(1,gap(e[1],i),1,gap(e[2],i));
            if (!c.accepts(combine(1,t,-1,j),false) ||
                !c.accepts(combine(1,j,-1,t),false)) continue;
            int w=0;
            for (int u:e) w+=(x[u]!=x[i]);
            if (w%2) return true;
            if (w==4 && x[5+e[0]]==x[5+e[3]] &&
                x[5+e[1]]==x[5+e[2]] && x[5+e[0]]!=x[5+e[1]]) return true;
            if (c.accepts(oppositeForm(t),false)) t=oppositeForm(t);
            if (!c.accepts(t,false)) continue;
            bool candidate=false;
            for (auto mn:{pair<int,int>{2,1},{3,1},{4,3}}) {
                int m=mn.first,n=mn.second;
                for (int k=0;k<4;++k) for (int l=0;l<4;++l) {
                    if (k==l || k+l==3) continue;
                    int a=e[k],b=e[l];
                    Form z=combine(n,gap(a,i),-m,gap(b,i));
                    int p=(n*(x[a]!=x[i])+m*(x[b]!=x[i]))%2;
                    int odd=x[a]!=x[e[3-k]];
                    if (!odd && p) continue;
                    int step=1+odd;
                    // The quotient z/t must be integral, and when the
                    // pair changes parity it must be p modulo two.
                    if (!c.accepts(combine(1,z,40,t),true) ||
                        !c.accepts(combine(40,t,-1,z),true)) {
                        candidate=true; break;
                    }
                    int first=-40+(odd?p:0);
                    int lft=0, rgt=80/step+1;
                    while (lft<rgt) {
                        int h=(lft+rgt)/2;
                        if (c.accepts(combine(1,z,-(first+step*h),t),true)) lft=h+1;
                        else rgt=h;
                    }
                    if (!c.accepts(combine(first+step*lft,t,-1,z),true)) {
                        candidate=true; break;
                    }
                }
            }
            if (!candidate) return true;
        }
        return false;
    }
    // In the 1+4 column configuration with three further copies of
    // the single copy's sign, the projected gaps are arithmetically
    // restricted. Evaluate the projection in a dimension-two gap span.
    template<class Region> bool triple(const Region &c) const {
        int i=-1,a=-1;
        if (count(x.begin(),x.begin()+5,'0')!=1) return false;
        for (int j=0;j<5;++j) if (x[j]=='0') i=j;
        vector<int> b;
        for (int j=0;j<5;++j) if (j!=i) {
            if (x[5+i]==x[5+j]) b.push_back(j);
            else a=j;
        }
        if (b.size()!=3) return false;
        // Two rows witnessing the independence of a and a b-difference.
        using Pair=array<long long,2>;
        Pair s{},p{};
        auto det=[](Pair v,Pair w)->long long{return v[0]*w[1]-v[1]*w[0];};
        auto dot=[](Form h,Form r)->long long {
            long long z=0;
            for(int l=1;l<5;++l) z+=1LL*h[l]*r[l];
            return z;
        };
        vector<Form> rows;
        for(const auto &r:c.rays) rows.push_back(r.p);
        auto v=gap(a,i), u=gap(b[1],b[0]), w=gap(b[2],b[0]);
        Form r0{},r1{};
        for (auto &r:rows) if (dot(v,r)) {r0=r;break;}
        auto pairOf=[&](Form h)->Pair{return {dot(h,r0),dot(h,r1)};};
        bool found=false;
        for(auto &r:rows){
            r1=r;
            if(det(pairOf(v),pairOf(u)) || det(pairOf(v),pairOf(w))) {found=true;break;}
        }
        if(!found)return false;
        // Verify that these two rows span the projected cone.
        Form h=det(pairOf(v),pairOf(u))?u:w;
        s=pairOf(v); p=pairOf(h);
        for(auto &r:rows) {
            Pair q={dot(v,r),dot(h,r)};
            long long L=det({q[0],s[1]},{q[1],p[1]}), R=det({s[0],q[0]},{p[0],q[1]});
            for(int j=1;j<5;++j)
                if (__int128(r[j])*det(s,p)!=__int128(L)*r0[j]+__int128(R)*r1[j]) return false;
        }
        auto projection=[&](int j){return det(s,pairOf(gap(j,i)));};
        sort(b.begin(),b.end(),[&](int a,int d){return projection(a)<projection(d);});
        long long m=projection(b[1])-projection(b[0]), n=projection(b[2])-projection(b[1]);
        long long d=gcd(m,n);
        m/=d; n/=d;
        if (m>n) {swap(m,n);swap(b[0],b[2]);}
        if(m>1 || n>4 || (m==0 && n!=1))return true;
        long long t=dot(combine(int(n),gap(b[1],b[0]),-int(m),gap(b[2],b[1])),r0);
        if(t%s[0]!=0)return true;
        int k=(int)((t/s[0])%4+4)%4;
        if(!m || n==3)return k!=2;
        if(n==1)return k==0;
        return k!=0;
    }

};

Cone initial() {
    Cone c;
    c.depth=7;
    c.strict=127;
    for (int i=0;i<7;++i) {
        Vec v{};
        if (i<5) v[i]=1;
        if (i==5) v[5]=5,v[6]=7;
        if (i==6) v[5]=7,v[6]=10;
        c.rays.push_back({v,Bits(127)^(Bits(1)<<i)});
    }
    c.finish();
    return c.clip({-1,0,0,0,0,2,2},true).clip({0,-1,-1,-1,-1,2,2},true);
}

// Primitive maximal minors give integral equations for the rational row
// span even when all the original minors vanish modulo five.
Big bgcd(Big a,Big b) {
    if (b<0) b=-b;
    while (b) {Big r=a%b; a=b; b=r;}
    return a;
}
using Exterior=array<Big,16>;
Exterior append(const Exterior &w,array<int,4> u) {
    Exterior v{};
    for (int k=0;k<16;++k) if (w[k]) {
        for (int i=0;i<4;++i) if (!(k&(1<<i))) {
            int sign=__builtin_popcount(unsigned(k>>(i+1)))%2?-1:1;
            v[k|(1<<i)]+=sign*w[k]*u[i];
        }
    }
    return v;
}
int verticalRank(const Cone &c, Exterior &w) {
    int rank=0;
    w[0]=1;
    for (const auto &a:c.rays) {
        auto v=append(w,{a.p[1],a.p[2],a.p[3],a.p[4]});
        Big g=0;
        for (Big t:v) g=bgcd(g,t);
        if (!g) continue;
        if (++rank==4) return 4;
        for (int i=0;i<16;++i) w[i]=v[i]/g;
    }
    return rank;
}
int verticalRank(const Cone &c) {
    Exterior w{};
    return verticalRank(c,w);
}
bool noColor(const Cone &c){
    Exterior w{};
    int rank=verticalRank(c,w);
    if (rank==4) return false;
    if (rank<2) return true;
    bool sum=false,col=false;
    for (int i=1;i<625;++i) {
        array<int,4> d;
        int y=0,s=0,mask=1;
        for (int k=0,x=i;k<4;++k,x/=5) {
            d[k]=x%5;
            y=(y+d[k])%5;
            mask|=1<<y;
            s+=y;
        }
        if ((sum || s%5==0) && (col || mask!=31)) continue;
        auto v=append(w,d);
        bool good=true;
        for (Big t:v) if (t%5) good=false;
        if (good) {
            if (s%5) sum=true;
            if (mask==31) col=true;
        }
        if (sum && col) return false;
    }
    return true;
}


// Check a corner obstruction on symbolic points. Noninjectivity of the
// map to physical points can only relax this necessary covering problem.
struct Pattern {
    int corner;
    int required;
    bool folded;
    array<Vec,5> shifts{};
    vector<Point> points;
    vector<array<int,5>> tiles;
    vector<vector<int>> through;
    vector<int> occupied;
    vector<char> legal;
    vector<char> out;

    void read() {
        corner=readInt(0,3);
        folded=corner>=2;
        corner%=2;
        required=readInt(1,8000);
        for (int j=1;j<5;++j) for (int k=1;k<5;++k)
            shifts[j][k]=folded?readInt(-12,12):int(k<=j);
        maxCore=max(maxCore,required);
        map<Point,int> ids;
        auto number=[&](Point p) {
            int n=int(points.size());
            auto a=ids.emplace(p,n);
            if (a.second) points.push_back(p);
            return a.first->second;
        };
        for (int i=0;i<required;++i) {
            Point p;
            for (int &x:p) x=readInt(-64,64);
            need(abs(p[5])==1 && number(p)==i);
        }
        set<array<int,5>> all;
        for (int u=0;u<required;++u) {
            auto p=points[u];
            for (int e : {1,-1}) for (int i=0;i<5;++i) {
                // Invert the i-th role, then apply all five roles.
                int ds=p[5]*(key[5+i]=='+'?1:-1);
                Point a=p;
                a[0]-=e*(key[i]-'0');
                for (int k=1;k<5;++k) a[k]-=e*ds*shifts[i][k];
                array<int,5> t;
                for (int j=0;j<5;++j) {
                    Point q=a;
                    q[0]+=e*(key[j]-'0');
                    for (int k=1;k<5;++k) q[k]+=e*ds*shifts[j][k];
                    q[5]=ds*(key[j+5]=='+'?1:-1);
                    t[j]=number(q);
                }
                need(t[i]==u);
                sort(t.begin(),t.end());
                need(adjacent_find(t.begin(),t.end())==t.end());
                all.insert(t);
            }
        }
        tiles.assign(all.begin(),all.end());
        through.resize(required);
        for (int j=0;j<int(tiles.size());++j)
            for (int v:tiles[j]) if (v<required) through[v].push_back(j);
        for (const auto &v:through) need(!v.empty() && v.size()<=10);
        occupied.assign(points.size(),-1);
        legal.resize(tiles.size());
        out.resize(points.size());
    }

    // The formal corner is (-s-(1-r)z, s+rz) + (eps,-2eps).
    // For an optional point, only test faces violated by the sample.
    bool outside(const Cone &c,int i) const {
        const auto &p=points[i];
        for (int a=-1;a<=1;++a) for (int b=-1;b<=1;++b) {
            if (a==0 && b==0) continue;
            Vec h={-a*p[0],-b*p[1],-b*p[2],-b*p[3],-b*p[4],
                   1+abs(a*b)+a-b,1+a*(1-corner)-b*corner};
            bool strict=a-2*b>0;
            if (i<required) {
                need(c.accepts(h,strict));
            } else if (value(h,c.sample)<int(strict) && c.accepts(opposite(h),!strict)) {
                return true;
            }
        }
        return false;
    }

    // Return a subset of the currently selected blocks whose joint
    // selection already makes coverage impossible. Finding a cover, even
    // in a subproblem, is a failure of the purported obstruction.
    vector<int> refute() {
        ++branches;
        int best=11, pivot=-1;
        array<int,10> options{};
        for (int i=0;i<required;++i) if (occupied[i]<0) {
            int n=0;
            array<int,10> here{};
            for (int j:through[i]) if (legal[j]) {
                bool ok=true;
                for (int u:tiles[j]) if (occupied[u]>=0) ok=false;
                if (ok) {
                    here[n++]=j;
                    if (n==best) break;
                }
            }
            if (n<best) best=n, pivot=i, options=here;
            if (!best) break;
        }
        need(pivot>=0);
        vector<int> reason;
        // Each legal block already blocked by a chosen block contributes
        // one such blocker. Every other legal block is tried below.
        for (int j:through[pivot]) if (legal[j]) {
            for (int u:tiles[j]) if (occupied[u]>=0) {
                reason.push_back(occupied[u]);
                break;
            }
        }
        for (int j=0;j<best;++j) {
            int x=options[j];
            for (int u:tiles[x]) occupied[u]=x;
            vector<int> r=refute();
            for (int u:tiles[x]) occupied[u]=-1;
            auto k=find(r.begin(),r.end(),x);
            if (k==r.end()) return r;
            r.erase(k);
            reason.insert(reason.end(),r.begin(),r.end());
        }
        sort(reason.begin(),reason.end());
        reason.erase(unique(reason.begin(),reason.end()),reason.end());
        return reason;
    }

    void check(const Cone &c) {
        if (folded) for (int j=1;j<5;++j) {
            Vec h=shifts[j];
            for (int k=1;k<=j;++k) --h[k];
            need(c.accepts(h,false) && c.accepts(opposite(h),false));
        }
        for (int i=0;i<int(points.size());++i) out[i]=outside(c,i);
        for (int i=0;i<int(tiles.size());++i) {
            legal[i]=true;
            for (int v:tiles[i]) if (out[v]) legal[i]=false;
        }
        need(refute().empty());
    }
};

using Dict=vector<Pattern>;
void tree(const Cone &c, Dict &d) {
    ++nodes;
    char kind;
    need(bool(cin>>kind));
    ++totals[kind];
    switch(kind) {
    case 'S': {
        Vec h;
        for (int &i:h) i=readInt(-64,64);
        need(!c.accepts(h,false) && !c.accepts(opposite(h),true));
        tree(c.clip(h,false),d);
        tree(c.clip(opposite(h),true),d);
        break;
    }
    case 'N':
        d.emplace_back();
        d.back().read();
        d.back().check(c);
        break;
    case 'I': {
        int i=readInt(0,int(d.size())-1);
        d[i].check(c);
        break;
    }
    case 'R': need(c.impossibleRatio()); break;
    case 'W': need(c.accepts({1,0,0,0,0,-1,-1},false)); break;
    case 'M': need(c.impossibleDistance()); break;
    case 'D': {
        auto eq=[&](Vec h){return c.accepts(h,false) && c.accepts(opposite(h),false);};
        need(eq({-1,1,1,0,0,0,0}));
        need(c.accepts({-2,0,0,0,0,1,0},false));
        if(key=="00111++++-") {
            need(eq({0,1,0,-1,0,0,0}) && eq({0,1,0,0,-1,0,0}));
            need(c.accepts({1,-6,0,0,0,0,0},false));
        } else {
            need(key=="00111+++-+" && eq({0,1,0,-1,-1,0,0}));
            need((eq({0,0,0,2,-1,0,0}) && c.accepts({1,0,0,-6,0,0,0},false))
                || (eq({0,0,0,1,-2,0,0}) && c.accepts({1,0,0,0,-7,0,0},false)));
        }
        break;
    }
    case 'C': {
        need(key=="01111+-+-+");
        auto eq=[&](Vec h){return c.accepts(h,false) && c.accepts(opposite(h),false);};
        need(eq({-1,1,1,1,1,0,0}));
        need(c.accepts({-1,0,0,0,0,0,1},false));
        // e=g3+g4, D=g2+g3+g4
        need(c.accepts({2,0,-1,-2,-2,0,0},true));
        break;
    }
    case 'B': {
        need(key=="00111+-+++");
        auto eq=[&](Vec h){return c.accepts(h,false) && c.accepts(opposite(h),false);};
        bool ok=false;
        for(int b:{1,2})
            if(eq({0,1,0,-b,0,0,0}) && eq({0,0,0,b-4,1,0,0}))ok=true;
        need(ok);
        break;
    }
    case 'A': {
        need(key=="01111++-++");
        auto equal=[&](Vec h){return c.accepts(h,false) && c.accepts(opposite(h),false);};
        need(equal({-1,1,3,0,0,0,0}));
        need(equal({0,0,1,-1,0,0,0}));
        need(equal({0,0,1,0,-1,0,0}));
        need(c.accepts({-4,0,0,0,0,1,0},false));
        need(c.accepts({1,0,-21,0,0,0,0},false));
        break;
    }
    case 'K': {
        need(key=="00111++-++");
        auto equal=[&](Vec h){return c.accepts(h,false) && c.accepts(opposite(h),false);};
        need(equal({-1,2,1,0,0,0,0}));
        need(equal({0,1,0,-1,0,0,0}));
        need(equal({0,1,0,0,-1,0,0}));
        need(c.accepts({-4,0,0,0,0,1,0},false));
        need(c.accepts({1,-3,0,0,0,0,0},false));
        break;
    }
    case 'Q': need(Tests{key}.doubleSum(c)); break;
    case 'U': {
        auto equal=[&](Vec h){return c.accepts(h,false)&&c.accepts(opposite(h),false);};
        need(key=="01111+++-+");
        need(equal({-1,1,0,0,0,0,0}));
        need(equal({0,0,1,-1,0,0,0}));
        need(equal({0,0,1,0,-1,0,0}));
        need(c.accepts({-2,0,0,0,0,0,1},false));
        need(c.accepts({-1,0,-8,0,0,1,0},false));
        break;
    }
    case 'F': need(Tests{key}.wrongPitch(c)); break;
    case 'Z':
    case 'J': {
        // Cover the rank-four projection by all still possible shape
        // sections. Intersections and repetitions need not be removed.
        vector<array<Vec,2>> parts;
        if(kind=='J'){
            need(verticalRank(c)==4);
            parts=shapeTests.candidates(c,4);
            need(int(parts.size())==readInt(1,1000));
        } else {
            need(verticalRank(c)==3);
            need(three::candidates(key,[&](Vec v,bool pos){return c.accepts(v,pos);},parts));
            need(int(parts.size())==readInt(0,1000));
        }
        for(auto pair:parts) {
            Cone q=c;
            bool empty=false;
            for(Vec h:pair) {
                for(int t:h)need(t==readInt(-48,48));
                if(h==Vec{} || empty)continue;
                if(q.accepts(h,true) || q.accepts(opposite(h),true)){
                    empty=true;
                    continue;
                }
                q=q.clip(h,false);
                q=q.clip(opposite(h),false);
            }
            if(empty){
                char x;need(bool(cin>>x) && x=='!');
                ++nodes;++totals[x];
            } else tree(q,d);
        }
        break;
    }
    case 'G': need(!shapeTests.survives(c,verticalRank(c))); break;
    case 'T': need(Tests{key}.projection(c,verticalRank(c))); break;
    case 'V': need(Tests{key}.triple(c)); break;
    case 'O': need(Tests{key}.opposite(c)); break;
    case 'H': need(Tests{key}.parity()); break;
    case 'E': need(Tests{key}.equalSums(c)); break;
    case 'L': need(c.lengthTest()); break;
    case 'P': need(c.paired()); break;
    case 'Y': need(noColor(c)); break;
    case '?':
        need(partial && readInt(1,100000000)==pending+1);
        ++pending;
        break;
    default:
        need(false);
    }
}

int main(int argc,char **argv) {
    ios_base::sync_with_stdio(false);
    cin.tie(nullptr);
    partial=(argc==2 && string(argv[1])=="--partial");
    need(argc==1 || partial);
    string tag;
    set<string> seen;
    while (cin>>tag) {
        need(tag=="CASE" && bool(cin>>key) && key.size()==10 && seen.insert(key).second);
        for (int j=0;j<5;++j) {
            need(key[j]=='0' || key[j]=='1');
            need(key[j+5]=='+' || key[j+5]=='-');
        }
        int n=count(key.begin(),key.begin()+5,'0');
        need(n==1 || n==2);
        need(count(key.begin()+5,key.end(),'+')>0 && count(key.begin()+5,key.end(),'-')>0);
        shapeTests=shapes::List(key);
        nodes=pending=maxDepth=maxRays=maxCoord=maxCore=0;
        branches=pairsChecked=0;
        totals.clear();
        Dict d;
        tree(initial(),d);
        need(bool(cin>>tag) && tag=="END");
        need(nodes==readInt(1,100000000) && pending==readInt(0,100000000));
        cout << key << " nodes " << nodes << " pending " << pending
             << " corner_leaves " << totals['N']+totals['I']
             << " triple_sections " << totals['Z'] << " sections " << totals['J'] << " vacant " << totals['!'] << " ratio " << totals['R'] << " distance " << totals['M']
             << " width " << totals['W'] << " length " << totals['L'] << " color " << totals['Y'] << " paired " << totals['P']
             << " double_sum " << totals['Q'] << " upper " <<totals['U'] << " pitch " << totals['F'] << " aligned " <<totals['D']<< " slope " <<totals['C']<< " bar " <<totals['B']<<" ladder " <<totals['A'] << " strip " <<totals['K'] << " shape " <<totals['G'] << " projection " << totals['T'] << " parity " << totals['H'] << " triple " << totals['V'] << " opposite "  << totals['O'] << " equal " << totals['E']
             << " branches "  << branches << " largest_core " << maxCore
             << " depth " << maxDepth << " rays " << maxRays
             << " coordinate " << maxCoord << " intersections " << pairsChecked << endl;
    }
    need(cin.eof() && !seen.empty());
}
