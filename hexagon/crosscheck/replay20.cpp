// Alternative replay for positive flows in the order-20 model.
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
constexpr int scale = 20;
constexpr Wide precision = first_quadrant[10];
constexpr Weight den = 1152000000000000LL;
int mod(int n, int m) { return (n % m + m) % m; }

// V^k basis modulo Phi_20 = X^8 - X^6 + X^4 - X^2 + 1.
// Coordinates represent points after multiplication by 20.
using Z = array<int,8>;
Z unit[20];
Wide sine[40];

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
            Z b = unit[mod(exponent+(reflection?-j:j),20)];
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
} transformZ[40];
Z rot(Z x,int a) { return transformZ[mod(a,20)](x); }
Z act(Z x,int e) { assert(0<=e && e<40); return transformZ[e](x); }
Z inverse(Z x,int e) { return act(x,e<20?mod(-e,20):e); }

void init() {
    for (int j=0;j<8;++j) unit[j][j]=1;
    for (int j=8;j<20;++j)
        unit[j] = unit[j-2]-unit[j-4]+unit[j-6]-unit[j-8];
    for (int j=0;j<10;++j) assert(unit[j]+unit[j+10]==Z{});
    for (const auto& z:unit) for (int v:z) assert(-1<=v && v<=1);
    for (int j=0;j<40;++j) {
        transformZ[j].init(j, j>=20);
        sine[j] = first_quadrant[min(j%20,20-j%20)] * (j<20?1:-1);
    }
    for (int j=0;j<40;++j)
        for (int k=0;k<20;++k) assert(inverse(act(unit[k],j),j)==unit[k]);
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
    int j=mod(-direction,40);
    Wide y=0;
    int bound=0;
    for(int v:z) {
        y+=sine[j]*v; bound+=abs(v);
        j+=2; if(j>=40) j-=40;
    }
    return {y,bound};
}
// Sign of det(exp(i*d*pi/20), p). If too close, equality must hold in Z[V].
int side(const Z& p,int d) {
    auto [x,err]=project(p,d);
    if (x>err) return 1;
    if (x< -err) return -1;
    assert(p==act(p,20+mod(d,20)));
    return 0;
}
int cmp(const Z& p,int normal,const Z& radius) {
    return side(p-rot(radius,normal),2*normal-10);
}

// Solve (1-V^e) z = y by a finite geometric sum and check the result.
Z divide(const Z& y,int e) {
    int n=20/gcd(20,e);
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
        auto [it,fresh]=terms.try_emplace(Flag{p,mod(d,20)},value);
        if (!fresh && !(it->second+=value)) terms.erase(it);
    }
    void check(const char* what) const {
        cerr<<what<<" remaining flags "<<terms.size()<<'\n';
        assert(terms.empty());
    }
};

using Planes=map<int,Z>;
struct Model {
    vector<Planes> regions;
    vector<pair<int,int>> X = {{0,1},{1,-1},{2,1}}, Y = {{0,-1},{1,1},{2,-1},{3,1}};
    Z move;
    bool reflected;
    explicit Model(bool extra) : reflected(extra) {
        move=scale*(unit[1]+unit[2]);
        vector<Z> r={radius(1,-3,0,1),radius(24,16,-6,-4),
                     radius(-25,-23,8,7),radius(-15,-9,6,3)};
        if (reflected) r={radius(20,19,-5,-5),radius(-13,-23,5,7),
                          radius(17,21,-3,-5),radius(-70,-21,21,7)};
        for(int i=0;i<int(r.size());++i) {
            Planes P;
            for(int j=0;j<20;++j) if(i!=3 || j%2) P[j]=r[i];
            regions.push_back(P);
        }
    }

    // Intersect two fans of support lines. On each line take the ordered
    // extrema of the feasible intersections to obtain its oriented edge.
    void outline(Sum& out,Planes H,Wide w,bool restricted=false) const {
        for(auto& [i,h]:H) {
            if(restricted && mod(2*i+10,20)>=4) continue;
            Z lo{},hi{};
            bool first=true;
            for(auto& [j,k]:H) if((i-j)%10) {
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
                out.add(lo,2*i+10,w);
                out.add(hi,2*i+10,-w);
            }
        }
    }
    void subtract(Sum& source, Sum& mask, Sum& target) const {
        for(auto [i,s]:X) {
            outline(source,regions[i],-s);
            for(auto [j,t]:Y) {
                Planes cut=regions[i];
                for(auto [k,h]:regions[j]) {
                    Z twice=rot(move,-k)+act(move,20+k);
                    for(int& v:twice){assert(v%2==0);v/=2;}
                    Z r=h-twice;
                    if(!cut.count(k) || side(cut[k]-r,-10)>0) cut[k]=r;
                }
                outline(mask,cut,-s*t);
            }
        }
        for(auto [i,t]:Y) outline(target,regions[i],-Wide(den)*t,true);
    }
};

struct Room {
    array<int,8> key;
    int begin,end;
};
struct Event { uint32_t index; int cell; };
struct Mesh {
    vector<Z> pts;
    vector<Weight> w;
    vector<Room> rooms;
    vector<int> ids,dirs;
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

    void read() {
        int s=0,n=0,m=0,k=0;
        Weight denominator=0;
        cin>>s>>denominator>>n>>m>>k;
        assert(cin && s==scale && denominator==den);
        assert(n>0 && n<5000000 && m>0 && m<5000000 && k>0 && k<=8*m);
        pts.reserve(n); rooms.reserve(m); w.resize(k+1);
        for(int i=0;i<n;++i) {
            int a[8]; for(auto& x:a) cin>>x;
            assert(cin); pts.push_back(decode(a));
        }
        for(int i=1;i<=k;++i) {
            cin>>w[i]; assert(cin && 0<w[i] && w[i]<den);
        }
        string text;
        getline(cin,text);
        assert(parse(text).empty());
        long long marked=0;
        for(int i=0;i<m;++i) {
            assert(getline(cin,text));
            vector<int> row=parse(text);
            int l=row.size(); assert(l>=14 && l%2==0 && l<2000);
            int size=(l-8)/2, count=0;
            Wide total=0;
            int a=ids.size();
            Room room={{},a,a+size};
            for(int h=0;h<8;++h) {
                int j=room.key[h]=row[h];
                assert(0<=j && j<=k);
                if(!j)continue;
                total+=w[j];++count;
            }
            assert(total==den && count>=2); marked+=count;
            int revolution=0;
            for(int j=0;j<size;++j) {
                int a=row[8+j], b=row[8+(j+1)%size];
                assert(a>=0 && a<n && b>=0 && b<n);
                int d=row[8+size+j], e=row[8+size+(j+1)%size];
                assert(d>=0 && d<40 && e>=0 && e<40);
                int turn=mod(e-d,40);
                assert(turn>0 && turn<20); revolution+=turn;
                auto v=pts[b]-pts[a];
                assert(side(v,d)==0 && side(v,d-10)>0);
                ids.push_back(a); dirs.push_back(d);
            }
            assert(revolution==40 && ids.size()<100000000);
            rooms.push_back(room);
        }
        while(getline(cin,text)) assert(parse(text).empty());
        assert(cin.eof());
        cerr<<"vertices "<<n<<" cells "<<m<<" marked "<<marked
            <<'\n';
    }
    void balance(const Model& model) const {
        vector<Event> events; events.reserve(ids.size()*2);
        for(int i=0;i<int(rooms.size());++i) {
            const Room& a=rooms[i];
            for(int j=a.begin;j<a.end;++j) {
                int k=j+1==a.end?a.begin:j+1;
                uint32_t d=dirs[j]%20;
                events.push_back({20*ids[j]+d,i+1});
                events.push_back({20*ids[k]+d,-i-1});
            }
        }
        sort(events.begin(),events.end(),[](Event a, Event b){return a.index<b.index;});
        Sum source,mask,target;
        for(size_t a=0,b;a<events.size();a=b) {
            uint32_t key=events[a].index;
            array<int,8> marked{}; array<Wide,8> weight{};
            int count=0;
            for(b=a;b<events.size() && events[b].index==key;++b) {
                int i=events[b].cell;
                int s=i>0?1:-1;
                count+=s;
                const Room& room=rooms[abs(i)-1];
                for(int h=0;h<8;++h) if(int j=room.key[h]) {
                    marked[h]+=s; weight[h]+=s*w[j];
                }
            }
            auto x=pts[key/20]; int d=key%20;
            for(int h=0;h<8;++h) {
                if(!count && !marked[h] && !weight[h]) continue;
                int e=(h%4)*5+(h/4)*20;
                auto z=inverse(x,e);
                int sign=h<4?1:-1;
                int t=mod(sign*(d-2*e),20);
                source.add(z,t,sign*count);
                mask.add(z,t,sign*marked[h]);
                if(weight[h]) for(int j=0;j<20;j+=2) {
                    int u=(t+2*j)%20;
                    if(u<4) target.add(rot(z+model.move,j),u,sign*weight[h]);
                    if(model.reflected) {
                        int b=mod(2*j-t,20);
                        if(b<4) target.add(act(z+model.move,20+j),b,-sign*weight[h]);
                    }
                }
            }
        }
        model.subtract(source,mask,target);
        source.check("source"); mask.check("legal set"); target.check("target");
    }
};


int main(int argc,char** argv) {
    assert(argc==2);
    string mode=argv[1];
    assert(mode=="18" || mode=="28");
    ios::sync_with_stdio(false);cin.tie(nullptr);
    exact::init();
    Model model(mode=="28");
    Mesh mesh;
    mesh.read();
    mesh.balance(model);
    cout<<"OK (10,"<<mode<<")\n";
}
