// Alternative replay of the three meshes and the two walk certificates.
// C++17 with __int128. Read decompressed mesh from stdin, then a separate walk file.
#ifdef NDEBUG
#error "This verifier requires assertions"
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <charconv>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <tuple>
#include <unordered_map>
#include <vector>

using namespace std;
using Wide = __int128;
using Weight = int64_t;
#include "angles.inc"

namespace exact {
constexpr int scale = 30;
constexpr Wide precision = first_quadrant[15];
constexpr Weight den = 1152000000000000LL;
int mod(int n, int m) { return (n % m + m) % m; }

// V^k basis modulo Phi_30 = X^8 + X^7 - X^5 - X^4 - X^3 + X + 1.
// Coordinates represent points after multiplication by 30.
using Z = array<int,8>;
Z unit[30];
Wide sine[60];

int small(long long x) {
    assert(-100000000 < x && x < 100000000);
    return int(x);
}
Z operator+(Z x, const Z& y) {
    for (int i=0;i<8;++i) x[i] = small(x[i]+y[i]);
    return x;
}
Z operator-(Z x, const Z& y) {
    for (int i=0;i<8;++i) x[i] = small(x[i]-y[i]);
    return x;
}
Z operator*(int k, Z x) {
    for (auto& a:x) a = small((long long)a*k);
    return x;
}

struct Action {
    struct Entry { int row, col, sign; };
    vector<Entry> entries;
    void init(int exponent, bool reflection) {
        for (int j=0;j<8;++j) {
            Z b = unit[mod(exponent+(reflection?-j:j),30)];
            for (int i=0;i<8;++i) if (b[i]) entries.push_back({i,j,b[i]});
        }
    }
    Z operator()(const Z& p) const {
        // Sum no more than 8 terms. Every matrix entry is -1, 0 or 1.
        Z x{};
        for (auto a:entries) x[a.row] += a.sign*p[a.col];
        for (int v:x) small(v);
        return x;
    }
} transformZ[60];
Z rot(Z x,int a) { return transformZ[mod(a,30)](x); }
Z act(Z x,int e) { assert(0<=e && e<60); return transformZ[e](x); }
Z inverse(Z x,int e) { return act(x,e<30?mod(-e,30):e); }

void init() {
    for (int j=0;j<8;++j) unit[j][j]=1;
    for (int j=8;j<30;++j)
        unit[j] = unit[j-3]+unit[j-4]+unit[j-5]-unit[j-1]-unit[j-7]-unit[j-8];
    for (int j=0;j<15;++j) assert(unit[j]+unit[j+15]==Z{});
    for (const auto& z:unit) for (int v:z) assert(-1<=v && v<=1);
    for (int j=0;j<60;++j) {
        transformZ[j].init(j, j>=30);
        sine[j] = first_quadrant[min(j%30,30-j%30)] * (j<30?1:-1);
    }
    for (int j=0;j<60;++j)
        for (int k=0;k<30;++k) assert(inverse(act(unit[k],j),j)==unit[k]);
}
Z decode(const int* a) {
    Z y{};
    for (int j=3;j>=0;--j) {
        small(a[j]); small(a[j+4]);
        y = rot(y,1)+rot(y,-1)+a[j]*unit[0]+a[j+4]*unit[1];
    }
    return y;
}
Z radius(int a,int b,int c,int d) {
    int p[]={a,b,c,d,0,0,0,0};
    return (scale/2)*decode(p);
}
struct Interval { Wide value, radius; };
Interval project(const Z& z,int direction) {
    int j=mod(-direction,60);
    Wide y=0;
    int bound=0;
    for(int v:z) {
        y+=sine[j]*v; bound+=abs(v);
        j+=2; if(j>=60) j-=60;
    }
    return {y,bound};
}
// Sign of det(exp(i*d*pi/30), p). If too close, equality must hold in Z[V].
int side(const Z& p,int d) {
    auto [x,err]=project(p,d);
    if (x>err) return 1;
    if (x< -err) return -1;
    assert(p==act(p,30+mod(d,30)));
    return 0;
}
int cmp(const Z& p,int normal,const Z& radius) {
    return side(p-rot(radius,normal),2*normal-15);
}

// Solve (1-V^e) z = y by a finite geometric sum and check the result.
Z divide(const Z& y,int e) {
    int n=30/gcd(30,e);
    assert(n>1);
    Z z{};
    for(int j=0;j<n-1;++j) z=z+(n-1-j)*rot(y,e*j);
    for(int& a:z) { assert(a%n==0); a/=n; }
    assert(z-rot(z,e)==y);
    return z;
}
} // namespace exact

using namespace exact;
struct Flag {
    Z p;
    int d;
    bool operator==(const Flag& f) const {return p==f.p && d==f.d;}
};
struct Hash {
    size_t operator()(const Flag& f) const {
        uint64_t h=f.d+1;
        for(int x:f.p) h=(h^uint32_t(x))*0x9e3779b185ebca87ULL;
        return h^(h>>25);
    }
};
struct Sum {
    unordered_map<Flag,Wide,Hash> terms;
    void add(Z p,int d,Wide value) {
        if (!value) return;
        auto [it,fresh]=terms.try_emplace(Flag{p,mod(d,30)},value);
        if (!fresh && !(it->second+=value)) terms.erase(it);
    }
    void check(const char* what) const {
        cerr<<what<<" remaining flags "<<terms.size()<<'\n';
        assert(terms.empty());
    }
};

using Planes=map<int,Z>;
struct Model {
    bool symmetric_chamber;
    int step;
    Weight limit;
    vector<Planes> regions;
    vector<pair<int,int>> X,Y;
    Z move[60];
    vector<pair<int,int>> images[30];
    Model(int n) {
        assert(n==10 || n==15 || n==30);
        symmetric_chamber=n==10;
        step=n==15?6:3;
        limit=(n==10?0:n==15?18:24)*(den/1000);
        for(int i=0;i<60;++i) move[i]=act(scale*unit[n==10?0:1],i);
        vector<Z> r;
        if (n==10) {
            r={radius(-3,-17,0,5),radius(4,13,-1,-3),radius(1,0,1,0),
               radius(-4,28,4,-8)};
            X={{0,1},{1,-1},{2,1}}; Y={{0,-1},{1,1},{2,-1},{3,1}};
        } else if (n==15) {
            r={radius(-2,-6,0,2),radius(-3,9,3,-3),radius(-3,6,3,-2),
               radius(0,-12,0,4)};
            X={{0,1},{1,-1},{2,1}}; Y={{0,-1},{1,1},{2,-1},{3,1}};
        } else {
            auto q=scale*(unit[1]+unit[29]-unit[3]-unit[27]);
            for(int& a:q){assert(a%2==0);a/=2;}
            r={5*q,8*q,13*q};
            X={{0,-1},{1,1}}; Y={{0,1},{1,-1},{2,1}};
        }
        for(int i=0;i<int(r.size());++i) {
            Planes P;
            for(int j=0;j<30;++j) if(i!=3 || (n==10 ? j%3==0 : j%2==1)) P[j]=r[i];
            regions.push_back(P);
        }
        // One representative for each direction orbit under target rotations.
        // Their increments modulo 30 have gcd 6 with 30 for all three models.
        for(int d=0;d<30;++d) for(int j=0;j<60;j+=step) {
            int t=mod(2*j+(j<30?d:-d),30);
            if(t<6) images[d].push_back({j,t});
        }
    }

    // Intersect two fans of support lines. On each line take the ordered
    // extrema of the feasible intersections to obtain its oriented edge.
    void outline(Sum& out,Planes H,Wide w,bool restricted=false) const {
        for(auto& [i,h]:H) {
            if(restricted && mod(2*i+15,30)>=6) continue;
            Z lo{},hi{};
            bool first=true;
            for(auto& [j,k]:H) if((i-j)%15) {
                Z x=divide(2*(rot(h,i)-rot(k,2*i-j)),2*(i-j));
                assert(!cmp(x,i,h) && !cmp(x,j,k));
                bool ok=true;
                for(auto& [u,r]:H) if(cmp(x,u,r)>0){ok=false;break;}
                if(!ok) continue;
                if(first) lo=hi=x;
                else {
                    if(side(x-lo,2*i)<0) lo=x;
                    if(side(x-hi,2*i)>0) hi=x;
                }
                first=false;
            }
            if(!first && lo!=hi) {
                out.add(lo,2*i+15,w);
                out.add(hi,2*i+15,-w);
            }
        }
    }
    void subtract(Sum& source, Sum& mask, Sum& target) const {
        for(auto [i,s]:X) {
            outline(source,regions[i],-s);
            for(auto [j,t]:Y) {
                Planes cut=regions[i];
                for(auto [k,h]:regions[j]) {
                    Z twice=rot(move[0],-k)+act(move[0],30+k);
                    for(int& v:twice){assert(v%2==0);v/=2;}
                    Z r=h-twice;
                    if(!cut.count(k) || side(cut[k]-r,-15)>0) cut[k]=r;
                }
                outline(mask,cut,-s*t);
            }
        }
        for(auto [i,t]:Y) outline(target,regions[i],-Wide(den)*t,true);
    }
};

struct Room {
    array<int,6> key;
    int begin,end;
};
struct Event { uint32_t index; int cell; };
struct Mesh {
    vector<Z> pts;
    vector<Weight> w;
    vector<Room> rooms;
    vector<int> ids,dirs,low;
    map<int,Weight> bad;
    static vector<int> parse(const string& line) {
        vector<int> data;
        const char* p=line.data(), *end=p+line.size();
        while(p!=end) {
            if(*p==' '||*p=='\t'||*p=='\r'){++p;continue;}
            int x=0;
            auto [q,code]=from_chars(p,end,x);
            assert(code==errc{} && q>p);
            data.push_back(x); p=q;
        }
        return data;
    }

    void read(const Model& model) {
        int s=0,n=0,m=0,k=0;
        Weight denominator=0;
        cin>>s>>denominator>>n>>m>>k;
        assert(cin && s==scale && denominator==den);
        assert(n>0 && n<5000000 && m>0 && m<5000000 && k>0 && k<5000000);
        pts.reserve(n); rooms.reserve(m); w.resize(k+1);
        for(int i=0;i<n;++i) {
            int a[8]; for(auto& x:a) cin>>x;
            assert(cin); pts.push_back(decode(a));
        }
        for(int i=1;i<=k;++i) {
            cin>>w[i]; assert(cin && -den<w[i] && w[i]<den);
        }
        string text;
        getline(cin,text);
        assert(parse(text).empty());
        long long marked=0;
        for(int i=0;i<m;++i) {
            assert(getline(cin,text));
            vector<int> row=parse(text);
            int l=row.size(); assert(l>=12 && l%2==0 && l<2000);
            int size=(l-6)/2, count=0;
            Wide total=0;
            int a=ids.size();
            Room room={{},a,a+size};
            for(int h=0;h<6;++h) {
                int j=room.key[h]=row[h];
                assert(0<=j && j<=k);
                if(!j)continue;
                total+=w[j];++count;
                if(w[j]<=model.limit) low.push_back(6*i+h);
                if(w[j]<=0) bad[6*i+h]=1-w[j];
            }
            assert(total==den && count>=2); marked+=count;
            int revolution=0;
            for(int j=0;j<size;++j) {
                int a=row[6+j], b=row[6+(j+1)%size];
                assert(a>=0 && a<n && b>=0 && b<n);
                int d=row[6+size+j], e=row[6+size+(j+1)%size];
                assert(d>=0 && d<60 && e>=0 && e<60);
                int turn=mod(e-d,60);
                assert(turn>0 && turn<30); revolution+=turn;
                auto v=pts[b]-pts[a];
                assert(side(v,d)==0 && side(v,d-15)>0);
                ids.push_back(a); dirs.push_back(d);
            }
            assert(revolution==60 && ids.size()<100000000);
            rooms.push_back(room);
        }
        while(getline(cin,text)) assert(parse(text).empty());
        assert(cin.eof());
        cerr<<"vertices "<<n<<" cells "<<m<<" marked "<<marked
            <<" low "<<low.size()<<" nonpositive "<<bad.size()<<'\n';
    }
    void balance(const Model& model) const {
        vector<Event> events; events.reserve(ids.size()*2);
        for(int i=0;i<int(rooms.size());++i) {
            const Room& a=rooms[i];
            for(int j=a.begin;j<a.end;++j) {
                int k=j+1==a.end?a.begin:j+1;
                uint32_t d=dirs[j]%30;
                events.push_back({30*ids[j]+d,i+1});
                events.push_back({30*ids[k]+d,-i-1});
            }
        }
        sort(events.begin(),events.end(),[](Event a, Event b){return a.index<b.index;});
        Sum source,mask,target;
        for(size_t a=0,b;a<events.size();a=b) {
            uint32_t key=events[a].index;
            array<int,6> marked{}; array<Wide,6> weight{};
            int count=0;
            for(b=a;b<events.size() && events[b].index==key;++b) {
                int i=events[b].cell;
                int s=i>0?1:-1;
                count+=s;
                const Room& room=rooms[abs(i)-1];
                for(int h=0;h<6;++h) if(int j=room.key[h]) {
                    marked[h]+=s; weight[h]+=s*w[j];
                }
            }
            auto x=pts[key/30]; int d=key%30;
            if(count) for(int j=0;j<30;j+=5) {
                source.add(rot(x,j),d+2*j,count);
                if(model.symmetric_chamber) source.add(act(x,30+j),2*j-d,-count);
            }
            for(int h=0;h<6;++h) if(marked[h]||weight[h]) {
                auto z=rot(x,-5*h);
                int t=mod(d-10*h,30);
                mask.add(z,t,marked[h]);
                if(model.symmetric_chamber) mask.add(act(z,30),-t,-marked[h]);
                if(weight[h]) for(auto [j,u]:model.images[t])
                    target.add(act(z+model.move[0],j),u,j<30?weight[h]:-weight[h]);
            }
        }
        model.subtract(source,mask,target);
        source.check("source"); mask.check("legal set"); target.check("target");
    }
};

struct Polygon {
    vector<Z> p;
    vector<int> d;
    Polygon(const Mesh& mesh,int i,int e,Z displacement={}) {
        auto& r=mesh.rooms.at(i);
        for(int j=r.begin;j<r.end;++j) {
            p.push_back(inverse(mesh.pts[mesh.ids[j]]+displacement,e));
            int t=mesh.dirs[j]-2*e;
            // Reflecting reverses left/right. Add a half-turn to keep positive inside.
            d.push_back(mod(e<30?t:30-t,60));
        }
    }
    bool excludes(const vector<Z>& other) const {
        for(size_t j=0;j<p.size();++j) {
            bool clear=true;
            for(const auto& z:other) if(side(z-p[j],d[j])>0){clear=false;break;}
            if(clear)return true;
        }
        return false;
    }
};
struct Domain {
    vector<Z> corners;
    vector<int> normals;
    Z h{};
    Interval level{};
    Domain(const Planes& P) {
        h=P.begin()->second;
        level=project(h,-15);
        int prev=P.rbegin()->first;
        for(auto [i,r]:P) {
            assert(h==r);
            normals.push_back(i);
            corners.push_back(divide(2*(rot(h,i)-rot(h,2*i-prev)),2*(i-prev)));
            prev=i;
        }
    }
    int compare(const Z& z,int i) const {
        auto [v,r]=project(z,2*i-15);
        if(v-r>level.value+level.radius)return 1;
        if(v+r<level.value-level.radius)return -1;
        return cmp(z,i,h);
    }
    bool contains(const Polygon& poly) const {
        for(int i:normals) for(const auto& z:poly.p)
            if(compare(z,i)>0)return false;
        return true;
    }
    bool misses(const Polygon& poly) const {
        for(int i:normals) {
            bool good=true;
            for(const auto& z:poly.p) if(compare(z,i)<0){good=false;break;}
            if(good)return true;
        }
        return poly.excludes(corners);
    }
};

struct Box {
    static constexpr int unit=1<<20, step=1<<11;
    int a=10*unit,b=-10*unit,c=a,d=b;
    static int floorScaled(Wide x) {
        constexpr Wide div=precision*scale;
        Wide t=x*unit;
        Wide k=t/div-(t%div<0);
        assert(-10*unit<k && k<10*unit);
        return int(k);
    }
    Box()=default;
    explicit Box(const Polygon& shape) {
        for(const auto& p:shape.p) {
            auto [x,u]=project(p,-15);
            auto [y,v]=project(p,0);
            a=min(a,floorScaled(x-u));b=max(b,floorScaled(x+u));
            c=min(c,floorScaled(y-v));d=max(d,floorScaled(y+v));
        }
        assert(a<=b && c<=d);
    }
    bool meets(const Box& z) const {
        return a<=z.b && z.a<=b && c<=z.d && z.c<=d;
    }
    template<class F>void each(F f) const {
        constexpr int off=10*unit;
        for(int i=(a+off)/step;i<=(b+off)/step;++i)
            for(int j=(c+off)/step;j<=(d+off)/step;++j)
                f(i*16384+j);
    }
};
struct Charge { int group; Weight amount; Box box; };

struct Walks {
    const Model& model;
    Mesh& mesh;
    vector<Domain> domains;
    map<tuple<int,Z,int>,Weight> tally;
    vector<Charge> amounts;
    unordered_map<int,vector<int>> candidates;
    vector<Box> boxes;
    vector<int> tested;
    int steps=0,credit=0,debit=0,comparisons=0,refinements=0;
    Walks(const Model& m,Mesh& p):model(m),mesh(p) {
        for(const auto& r:m.regions)domains.emplace_back(r);
        for(int key:mesh.low) {
            Box b(Polygon(mesh,key/6,5*(key%6)));
            int pos=boxes.size();boxes.push_back(b);
            b.each([&](int i){candidates[i].push_back(pos);});
        }
        tested.resize(boxes.size());
    }
    void legal(Polygon& q) const {
        const auto& h=domains;
        if(model.step==6) {
            assert(h[0].contains(q) || (h[2].contains(q) && h[1].misses(q)));
        } else {
            assert(h[1].contains(q) && h[0].misses(q));
        }
        for(auto& z:q.p)z=z+model.move[0];
        if(model.step==6) {
            assert((h[1].contains(q) && h[0].misses(q)) ||
                   (h[3].contains(q) && h[2].misses(q)));
        } else {
            assert(h[0].contains(q) || (h[2].contains(q) && h[1].misses(q)));
        }
        for(auto& z:q.p)z=z-model.move[0];
    }
    void high(const Polygon& p) {
        Box bounds(p);
        bounds.each([&](int i) {
            auto it=candidates.find(i);
            if(it==candidates.end())return;
            for(int k:it->second) {
                if(tested[k]==debit || !boxes[k].meets(bounds))continue;
                tested[k]=debit;
                int key=mesh.low[k];
                Polygon t(mesh,key/6,5*(key%6));
                ++comparisons;
                assert(p.excludes(t.p) || t.excludes(p.p));
            }
        });
    }

    void read(const char *path) {
        ifstream f(path);assert(f);
        string text;
        map<int,int> sizes;
        while(getline(f,text)) {
            auto a=Mesh::parse(text);
            assert(a.size()>=4 && a.size()%2==0 && a.size()<500);
            int r=a[0],h=a[1];
            assert(r>=0 && r<int(mesh.rooms.size()) && 0<=h && h<6 && a[2]==5*h);
            auto it=mesh.bad.find(6*r+h);assert(it!=mesh.bad.end());
            auto gain=it->second;mesh.bad.erase(it);
            ++sizes[a.size()-2];
            int layer=0;
            Z delta{};
            for(size_t j=2;j<a.size();++j) {
                int e=a[j];assert(e>=0 && e<60);
                int src=e%5+5*(e/30),dst=10+e%model.step;
                if(j%2){
                    assert(layer==dst);delta=delta-model.move[e];layer=src;
                }else assert(layer==src);
                Polygon q(mesh,r,e,delta);
                legal(q);++steps;
                if(j%2) {
                    ++debit;
                    high(q);
                    auto& total=tally[{e,delta,r}];
                    assert(total<=den-gain);total+=gain;
                } else {
                    ++credit;delta=delta+model.move[e];layer=dst;
                }
            }
            assert(!layer && delta==Z{});
        }
        assert(f.eof() && mesh.bad.empty() && debit==credit);
        cerr<<"walks";
        for(auto [length,num]:sizes) cerr<<" ("<<length<<","<<num<<")";
        cerr<<"\nlegal steps "<<steps<<" debits "<<debit<<" separations "<<comparisons<<'\n';
    }

    // The list stays sorted by group. Add every repeated charge on the
    // same cell, then use disjoint interiors across distinct cells.
    Weight bound(const vector<int>& indices,int x,int y,int size) {
        Wide total=0;
        Weight biggest=0;
        int group=-1;
        for(int id:indices) {
            const auto& item=amounts[id];
            if(item.group!=group) {total+=biggest;biggest=0;group=item.group;}
            biggest=max(biggest,item.amount);
        }
        total+=biggest;
        if(total<model.limit)return Weight(total);
        assert(size>1);
        ++refinements;
        Weight best=0;
        int s=size/2;
        for(int i:{x,x+s})for(int j:{y,y+s}) {
            Box b;b.a=i;b.b=i+s-1;b.c=j;b.d=j+s-1;
            vector<int> next;
            for(int id:indices)if(amounts[id].box.meets(b))next.push_back(id);
            best=max(best,bound(next,i,j,s));
        }
        return best;
    }
    void check() {
        unordered_map<int,vector<int>> tiles;
        int group=-1,oldE=-1;
        Z oldDelta{};
        for(auto& [key,value]:tally) {
            auto& [e,delta,i]=key;
            if(e!=oldE || delta!=oldDelta) {
                oldE=e;oldDelta=delta;++group;
            }
            int pos=amounts.size();
            Box b(Polygon(mesh,i,e,delta));
            amounts.push_back({group,value,b});
            b.each([&](int k){tiles[k].push_back(pos);});
        }
        Weight largest=0;
        for(const auto& [k,list]:tiles) {
            int x=(k/16384)*Box::step-10*Box::unit;
            int y=(k%16384)*Box::step-10*Box::unit;
            largest=max(largest,bound(list,x,y,Box::step));
        }
        cerr<<"distinct motions "<<group+1<<" subdivisions "<<refinements
            <<" debit upper bound "<<largest<<" < "<<model.limit<<'\n';
        assert(largest<model.limit);
    }
};

int main(int argc,char** argv) {
    ios::sync_with_stdio(false);cin.tie(nullptr);
    assert(argc==2 || argc==3);
    string which=argv[1];
    assert((which=="10" && argc==2) || ((which=="15" || which=="30") && argc==3));
    exact::init();
    Model model(stoi(which));
    Mesh mesh;
    mesh.read(model);
    mesh.balance(model);
    if(model.symmetric_chamber) {
        assert(mesh.bad.empty());
    } else {
        Walks walks(model,mesh);
        walks.read(argv[2]);
        walks.check();
    }
    cout<<"OK "<<which<<'\n';
}
