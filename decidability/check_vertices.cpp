/*
 * Replay the five-copy certificates with integer arithmetic.
 * C++17, with a compiler supporting __int128. No solver or data downloads.
 * The two real parameters of the rectangles are in turns and in units 1/H.
 * See 五等分的六点检验.md for the geometry and the omitted-edge relaxation.
 */
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
using I = std::int64_t;
using Wide = __int128;
using Interval = std::pair<int,int>;
using std::abs;
using std::max;
using std::min;
using std::vector;
constexpr int A=360*16384, H=100*262144, LO=40*16384, HI=230*16384;
constexpr int ST=6*(H/100), TT=120*(H/100), D=5;
constexpr I K=I(1)<<50;
constexpr I pi0=3537118876014220; // floor(2^50 pi)
constexpr int NMAX=800;
void require(bool a,const char *msg) {
    if(!a) throw std::runtime_error(msg);
}
struct Point {
    I x,y;
    Point operator+(const Point &w) const {return {x+w.x,y+w.y};}
    Point operator-(const Point &w) const {return {x-w.x,y-w.y};}
};
// With nonnegative operands these divide downward or upward.
I down(I a,I b) {return I((Wide(a)*b)>>50);}
I up(I a,I b) {return I((Wide(a)*b+K-1)>>50);}
I sq(I x) {return down(abs(x),abs(x));}
I sq_up(I x) {return up(abs(x),abs(x));}
I fixed(I v,I d) {return I(Wide(v)*K/d);}
I quot_up(I v,I d) {return I((Wide(v)*K+d-1)/d);}

// cos and sin of 2*pi*p/d, with error at most 128/K per coordinate.
constexpr I F=K*64;
template<I S=K> Point unit(I p,I d) {
    p%=d;
    if(p<0) p+=d;
    int sx=1,sy=1;
    if(2*p>d) {p=d-p;sy=-1;}
    p*=2;
    if(2*p>d) {p=d-p;sx=-1;}
    constexpr I pi_scaled=S==K?pi0:pi0*64+8;
    I u=I(Wide(p)*pi_scaled/d),uu=I(Wide(u)*u/S);
    I c=S,s=u,ct=S,st=u;
    for(int j=2;j<=26;j+=2) {
        ct=I(Wide(ct)*uu/S)/((j-1)*j);
        st=I(Wide(st)*uu/S)/(j*(j+1));
        c+=(j&2)?-ct:ct;
        s+=(j&2)?-st:st;
    }
    return {sx*c,sy*s};
}

// Each edge is unused (1), directed into this node (2) or out (4).
int reverse_edges(int s) {return (s&1)|((s&2)<<1)|((s&4)>>1);}

struct States {
    // [position][P status][positive edge domain][negative edge domain]
    int mask[6][3][8][8]={};
    explicit States(int mirror) {
        int count=0;
        for(int v=0;v<4096;v++) {
            auto x=[&](int i){return (v>>((i+6)%6))&1;};
            auto h=[&](int i){return (v>>(6+(i+6)%6))&1;};
            int y[6];
            bool ok=true;
            for(int k=0;k<6;k++) {
                y[k]=x(k)+x(k-2)+(mirror?h(k+1):x(k-1));
                int other=h(k)+h(k+2)+(mirror?x(k-1):h(k+1));
                if(y[k]>1||y[k]!=other) ok=false;
            }
            if(!ok) continue;
            require(count<16,"extra state");
            for(int k=0;k<6;k++) for(int a=1;a<=4;a*=2) for(int b=1;b<=4;b*=2) {
                if((a==4)!=x(k)||(b==4)!=h(k)) continue;
                int w=y[k]+(a==2)+(b==2);
                if(w>1) continue;
                for(int l=1;l<8;l++) if(a&l) for(int r=1;r<8;r++) if(r&b) {
                    mask[k][0][l][r]|=1<<count; // unknown
                    mask[k][w?1:2][l][r]|=1<<count;
                }
            }
            count++;
        }
        require(count==16,"wrong state count");
    }
    int project(int parent,const int obs[],const int edges[]) const {
        int all=65535;
        for(int k=0;k<6;k++) {
            all&=mask[k][obs[k]][edges[k]][edges[k+6]];
            if(!all) return 0;
        }
        if(parent<0) return 7;
        int out=0,k=parent%6;
        for(int i=1;i<=4;i*=2) {
            int a=parent<6?i:edges[k],b=parent>=6?i:edges[k+6];
            if(all&mask[k][obs[k]][a][b]) out|=i;
        }
        return out;
    }
};
const States states[2]={States(0),States(1)};

// mode 0 uses t, mode 1 uses w=(1-cos(pi/n))/t, mode 2 uses w for a fixed n.
// For mode 2 l is the integer rotation step, h is 0, sign(n) chooses the vertices.
struct Cell {
    int mirror,mode,l,h,u,v,n,theta,s,depth;
    void validate() const {
        require((mirror==0||mirror==1)&&mode>=0&&mode<=2,"type");
        require(u>=(mode?ST:0)&&v<=(mode?2*H:TT)&&u<v,"vertical range");
        require(theta>=0&&theta<=A&&s>=-H&&s<=5*H&&depth>=1&&depth<=D,"seed");
        require(n>=-NMAX&&n<=NMAX,"n");
        if(mode<2) {
            require(l>=LO&&h<=HI&&l<h&&h-l<=24*16384,"turns");
            require(mode==0?n==0:n>=11,"cutoff");
        } else {
            require(abs(n)>=7&&std::gcd(abs(n),6)==1&&l>0&&l<abs(n)&&h==0,"fixed polygon");
        }
    }
};

struct Verifier {
    Cell c;
    Point wave[2*D+1][6],der[2*D+1][6];
    I L,U,a,a2,delta,delta2,tmax,low[6],high[6],s;
    const States *table;
    I calls=0;
    void setup(Cell cell) {
        c=cell;
        c.validate();
        table=&states[c.mirror];
        L=fixed(c.u,H);
        U=fixed(c.v,H)+1;
        s=fixed(c.s,H);
        if(c.mode==2) return;
        delta=I((Wide(c.h-c.l)*(pi0+1))/A)+1;
        delta2=(sq_up(delta)+1)/2;
        for(int j=-c.depth;j<=c.depth;j++) for(int k=0;k<6;k++) {
            Point z=unit(-2*c.theta-I(j)*(c.l+c.h)-I(k)*(A/3),2*A);
            wave[j+D][k]=z;
            der[j+D][k]={j*z.y,-j*z.x};
        }
        if(c.mode==1) {
            a=pi0/c.n+1;
            a2=sq_up(a);
            tmax=quot_up(a2,2*L);
            for(int k=0;k<6;k++) {
                I d=3-min(k,6-k);
                I p=fixed(9-d*d,9);
                low[k]=down(L,max(I(0),p-(a2+9)/10));
                high[k]=up(U,p+1);
            }
        }
    }
    // 1 strictly inside, 2 strictly outside, 0 no assertion.
    int global(Point g,Point dg,int mass,int k) const {
        // Each sum contains at most 11 unit vectors. Derivative errors
        // are bounded by 128*30/K and delta < 0.21.
        I x=g.x,y=g.y;
        I dx=up(abs(dg.x),delta)+mass*delta2+4096;
        I dy=up(abs(dg.y),delta)+mass*delta2+4096;
        I Y=abs(y)+dy;
        if(c.mode==0) {
            I xx=max(I(0),abs(x)-dx),yy=max(I(0),abs(y)-dy);
            if(x-dx+down(L,sq(xx)+sq(yy))/2>0) return 2;
            I X=abs(x)+dx;
            if(x+dx+(up(U,sq_up(X)+sq_up(Y))+1)/2< -fixed(ST,H)-1) return 1;
            return 0;
        }
        I B=abs(x+s)+dx+1;
        dx+=up(a,Y)+(up(a2,B)+1)/2;
        Y+=up(a,B);
        I m=dx+up(a,Y)+(up(a2,abs(x)+dx)+1)/2;
        if(x-m+low[k]>0) return 2;
        I den=K-up(tmax,max(I(0),dx-x));
        if(den>0 && x+m+high[k]<0 &&
           Wide(2)*den*(-x-m-high[k])>Wide(tmax)*sq_up(Y)) return 1;
        return 0;
    }
    int tree(Point f,Point df,int mass,int j,int parent,int depth) {
        calls++;
        int obs[6],edges[12];
        for(int k=0;k<6;k++) {
            obs[k]=global(f+wave[D+j][k],df+der[D+j][k],mass+j*j,k);
            edges[k]=edges[k+6]=7;
        }
        if(depth>0) for(int i=0;i<12;i++) if(i!=parent&&obs[i%6]!=2) {
            int k=i%6,l=j+(i<6?1:-1);
            int child=tree(f+wave[D+j][k]-wave[D+l][k],
                           df+der[D+j][k]-der[D+l][k],
                           mass+j*j+l*l,l,(i+6)%12,depth-1);
            if(!child) return 0;
            edges[i]=reverse_edges(child);
        }
        return table->project(parent,obs,edges);
    }
};

// For the remaining smaller polygons test all of their supporting half-planes.
// This part uses a finer scale 2^56. Each component error of a normalized
// position is < 2300 units. The dot and squared norm tests include margins.
struct Polygon {
    Cell c;
    const States *table;
    Point wave[2*D+1][6];
    vector<Point> normals[6];
    I w[2],rhs[2],defect,s,count=0;
    static I prod(I x,I y) {return I(Wide(x)*y/F);}
    void setup(Cell cell) {
        c=cell;
        c.validate();
        table=&states[c.mirror];
        int n=abs(c.n);
        I cn=unit<F>(1,2*n).x;
        defect=F-cn;
        w[0]=I(Wide(c.u)*F/H);
        w[1]=I(Wide(c.v)*F/H);
        for(int a=0;a<2;a++) rhs[a]=prod(cn,w[a]);
        s=I(Wide(c.s)*F/H);
        for(int k=0;k<6;k++) {
            // In the moving frame a rotation by j steps permutes the normals.
            I a=I(c.theta+k*(A/6))*n;
            for(int j=-c.depth;j<=c.depth;j++)
                wave[D+j][k]=unit<F>(-a-I(A)*j*c.l,I(A)*n);
            normals[k].resize(n);
            for(int i=0;i<n;i++)
                normals[k][i]=unit<F>(I(A/2)*(2*i+(c.n>0))-a,I(A)*n);
        }
    }
    int status(Point g,int k) const {
        constexpr I e=8192;
        if(g.x>2048) return 2;
        I x=prod(defect,g.x),y=prod(defect,g.y);
        I x0=x+w[0],x1=x+w[1];
        Wide yy=Wide(y)*y;
        Wide z0=Wide(x0)*x0+yy,z1=Wide(x1)*x1+yy;
        constexpr Wide slack=Wide(65536)*F;
        if(z0+slack<Wide(rhs[0])*rhs[0]&&z1+slack<Wide(rhs[1])*rhs[1]) return 1;
        if(z0>Wide(w[0])*w[0]+slack&&z1>Wide(w[1])*w[1]+slack) return 2;
        bool sure=true;
        for(Point u:normals[k]) {
            I py=prod(y,u.y);
            I v0=prod(x0,u.x)+py-rhs[0],v1=prod(x1,u.x)+py-rhs[1];
            if(v0>e&&v1>e) return 2;
            if(v0>=-e||v1>=-e) sure=false;
        }
        return sure?1:0;
    }
    int tree(Point f,int j,int parent,int depth) {
        count++;
        int obs[6],edges[12];
        for(int k=0;k<6;k++) {
            obs[k]=status(f+wave[D+j][k],k);
            edges[k]=edges[k+6]=7;
        }
        if(depth>0) for(int i=0;i<12;i++) if(i!=parent&&obs[i%6]!=2) {
            int k=i%6,l=j+(i<6?1:-1);
            int child=tree(f+wave[D+j][k]-wave[D+l][k],l,(i+6)%12,depth-1);
            if(!child) return 0;
            edges[i]=reverse_edges(child);
        }
        return table->project(parent,obs,edges);
    }
};

using Key=std::array<int,3>; // mirror, signed n, step
using Cover=std::map<Key,vector<Interval>>;
vector<Interval> merge(vector<Interval> z) {
    std::sort(z.begin(),z.end());
    vector<Interval> ans;
    for(auto [l,r]:z) {
        if(ans.empty()||l>ans.back().second) ans.push_back({l,r});
        else ans.back().second=max(ans.back().second,r);
    }
    return ans;
}
// Check the whole rectangle. Each open strip is covered by a union of
// closed boxes that also covers both bounding vertical lines.
void coverage(const vector<Cell>& cells,int b,int mode) {
    vector<int> cuts{LO,HI};
    for(auto &r:cells) if(r.mirror==b&&r.mode==mode) {
        cuts.push_back(r.l);cuts.push_back(r.h);
    }
    std::sort(cuts.begin(),cuts.end());
    for(size_t i=1;i<cuts.size();i++) if(cuts[i-1]<cuts[i]) {
        vector<Interval> ys;
        for(auto &r:cells)
            if(r.mirror==b&&r.mode==mode&&r.l<=cuts[i-1]&&r.h>=cuts[i])
                ys.push_back({r.u,r.v});
        auto z=merge(ys);
        require(z.size()==1&&z[0]==Interval(mode?ST:0,mode?2*H:TT),"hole in a rectangle");
    }
}
void residual(const Cell& r,Cover &need) {
    for(int n=7;n<r.n;n++) if(std::gcd(n,6)==1) {
        for(int h=int((I(n)*r.l+A-1)/A);h<=I(n)*r.h/A;h++)
            for(int sign:{-1,1}) need[{r.mirror,sign*n,h}].push_back({r.u,r.v});
    }
}
void finish(const Cover& need,const Cover& done) {
    for(auto &[key,ys]:need) {
        auto it=done.find(key);
        require(it!=done.end(),"missing small polygon");
        auto all=merge(it->second);
        for(auto [l,h]:merge(ys)) {
            bool yes=false;
            for(auto [a,b]:all) if(a<=l&&b>=h) yes=true;
            require(yes,"hole for a small polygon");
        }
    }
}
} // namespace

int main(int argc,char **argv) {
    int row=0;
    try {
        std::ifstream input(argc>1?argv[1]:"vertex_cells.txt");
        require(bool(input),"missing certificate file");
        Cell r{};
        Polygon p;
        Verifier q;
        vector<Cell> base;
        Cover need,done;
        int total[2][3]={},largest=0,depth=0;
        while(input>>r.mirror) {
            row++;
            require(bool(input>>r.mode>>r.l>>r.h>>r.u>>r.v>>r.n>>r.theta>>r.s>>r.depth),
                    "partial record");
            if(r.mode==2) {
                p.setup(r);
                require(!p.tree({-p.s,0},0,-1,r.depth),"unverified polygon record");
                done[{r.mirror,r.n,r.l}].push_back({r.u,r.v});
            } else {
                q.setup(r);
                require(!q.tree({-q.s,0},{0,0},0,0,-1,r.depth),"unverified global record");
                base.push_back(r);
                if(r.mode==1) {
                    residual(r,need);
                    largest=max(largest,r.n);
                }
            }
            depth=max(depth,r.depth);
            total[r.mirror][r.mode]++;
        }
        require(input.eof(),"bad record");
        for(int b=0;b<2;b++) {
            for(int mode=0;mode<2;mode++) coverage(base,b,mode);
            std::cout<<"mirror="<<b<<" disk="<<total[b][0]<<" scaled="<<total[b][1]
                     <<" polygon="<<total[b][2]<<'\n';
        }
        std::cout<<"cutoff="<<largest<<" depth="<<depth<<" signed exceptions="<<need.size()
                 <<" records="<<row<<" nodes="<<p.count+q.calls<<std::endl;
        finish(need,done);
        std::cout<<"All five-copy vertex certificates and covers passed.\n";
        return 0;
    } catch(const std::exception& e) {
        std::cerr<<"Record "<<row<<": "<<e.what()<<"\n";
        return 1;
    }
}
