#pragma once
// A uniform check of both remaining rotation-partner arrangements.
// All exclusions use closed parameter boxes and strict integer signs.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
using namespace std;
using I=int64_t;
using W=__int128_t;
constexpr I F=65536;             // one degree
constexpr I U=I(1)<<22;          // one unit of distance
constexpr I TURN=360*F;
constexpr I CUT=U/64;
constexpr int J=32;
inline void check(bool yes) { if (!yes) throw logic_error("invalid rotation certificate"); }
inline I up(I x, I y=U) { return (x+y-1)/y; }  // used only for x>=0, y>0
inline I cosine(I a) {
    a%=TURN;
    if(a<0)a+=TURN;
    if(a>TURN/2)a=TURN-a;
    if(a>TURN/4)return -cosine(TURN/2-a);
    constexpr I M=I(1)<<40;
    I x=I(W(3141592653589793LL)*a*M/(W(180)*F*1000000000000000LL));
    I y=I(W(x)*x/M),v=M,s=M;
    for(int k=1;k<=10;k++) {
        v=I(W(v)*y/(W(M)*(2*k-1)*(2*k)));
        s+=(k%2?-v:v);
    }
    return s/(M/U);
}

// A state is (a,b,y) encoded by 2*a+b+y, with a,b<=y.
// A bit mask describes a set of states. Kind numbers follow the manuscript.
struct Logic {
    unsigned hop[16][32]{}, join[16][16]{};
    unsigned allow[6][32]{}, by[5]{}, edge[64]{};
    static unsigned flip(unsigned w) {
        return (w&19)|((w&4)<<1)|((w&8)>>1);
    }
    unsigned output(unsigned mask) const {
        unsigned r=0;
        for(int i=0;i<5;i++)if(mask&by[i])r|=1u<<i;
        return r;
    }
    explicit Logic(int type) {
        check(type==2||type==4);
        int count=0;
        for(int bits=0;bits<4096;bits++) {
            auto a=[&](int j){return bits>>((j+6)%6)&1;};
            auto b=[&](int j){return bits>>(6+(j+6)%6)&1;};
            int w[6]={};
            bool ok=true;
            for(int j=0;j<6;j++) {
                int y=a(j)+a(j-2)+(type==4?a(j-1):b(j+1));
                int z=b(j)+b(j+2)+(type==4?b(j+1):a(j-1));
                if(y!=z||y>1)ok=false;
                w[j]=2*a(j)+b(j)+y;
            }
            if(!ok)continue;
            check(count<16);
            for(int j=0;j<6;j++)for(unsigned m=0;m<32;m++)
                if((m>>w[j])&1)allow[j][m]|=1u<<count;
            by[w[0]]|=1u<<count;
            count++;
        }
        check(count==16);
        for(int m=0;m<64;m++) {
            unsigned a=65535;
            for(int k=1;k<6;k++)if(m>>k&1)a&=allow[k][1];
            edge[m]=output(a);
        }
        for(int p=0;p<16;p++)for(int q=0;q<16;q++)
            for(int i=0;i<4;i++)if(p>>i&1)
                for(int j=0;j<4;j++)if(q>>j&1) {
                    // (a_{-1}, b_0) at the left, (b_1,a_0) at the right.
                    int y=1-(i>>1)-(j>>1),a=j&1,b=i&1;
                    if(y<max(a,b))continue;
                    int id=y+2*a+b;
                    join[p][q]|=1u<<id;
                    for(int m=0;m<32;m++)if(m>>id&1)hop[p][m]|=1u<<(2*a+(j>>1));
                }
    }
};

struct Box {
    I l,r,a,b;         // rotation (degrees*F), then C or rho (units 1/U)
    int chart;         // 0: C>=CUT/U; 1: C<=CUT/U
    pair<Box,Box> halves(int axis) const {
        Box u=*this,v=*this;
        if(!axis) {
            check(r-l>=2);
            u.r=v.l=(l+r)/2;
        } else {
            check(axis==1&&b-a>=2);
            u.b=v.a=(a+b)/2;
        }
        return {u,v};
    }
};
struct Seed {
    I angle=0,depth=0; // target direction, radial depth D
    int phase=0,levels=1,width=2;
    void validate() const {
        check(angle>=0&&angle<TURN&&depth>=0&&depth<=5*U);
        check(phase==0||phase==1);
        check(1<=levels&&levels<=5&&1<=width&&width<=8&&levels*width<=J);
    }
};
struct Offset {I a,b,e,f;}; // Re,Im and their respective absolute errors.
struct Pos {Offset z;int j,k;};

#include "normal.hpp"

struct Bound {
    const Normals* ng=nullptr;
    I amin,amax,cmin,cmax,rmin,rmax,x,x2,theta,theta2;
    explicit Bound(const Box& b,int n) {
        check(31<=n&&n<=20000&&b.l>=0&&b.l<=b.r&&b.r<=TURN);
        amin=b.l; amax=b.r;
        x=up(355*U,113*n);
        x2=up(x*x);
        theta=x;theta2=x2;
        I h=up(x*x,2*U);
        check(0<=b.a&&b.a<=b.b&&b.b<=2*U);
        if(b.chart==0) {
            check(b.a>=CUT);
            cmin=b.a;cmax=b.b;
            rmin=0;rmax=min(2*U,up(h*U,b.a));
        } else {
            check(b.chart==1);
            rmin=b.a;rmax=b.b;
            cmin=0;cmax=b.a?min(CUT,up(h*U,b.a)):CUT;
        }
    }
};

// For a target beta and the true seed direction theta, use the moving basis
// exp(i(theta+j*alpha+k*pi/3)). In this basis a point is 1+C*(-D+Z).
// r changes j only. H^l adds exp(-i(theta+j*alpha))*(eta^(-k-l)-eta^(-k)).
struct Tree:Bound {
    const Logic &g;
    Seed s;
    Offset inc[2*J+1][6][6];
    int visits=0;
    Tree(const Bound& b,const Logic& t):Bound(b),g(t){}
    void prepare(Seed z) {
        z.validate();s=z;
        I center=(amin+amax)/2;
        I da=up((amax-center)*355*U,180*F*113);
        int maxj=s.levels*s.width;
        for(int j=-maxj;j<=maxj;j++){
            I d=min(2*U,abs(j)*da);
            I cx[6],sy[6];
            for(int k=0;k<6;k++) {
                I arg=-s.angle-j*center-k*60*F;
                cx[k]=cosine(arg);
                sy[k]=cosine(90*F-arg);
            }
            for(int k=0;k<6;k++)for(int h=0;h<6;h++) {
                I a=cx[h]-cx[k],b=sy[h]-sy[k];
                // Each trigonometric evaluation is within 2/U.
                auto error=[&](I y){return 4+min(2*d,up(d*(abs(y)+4+d)));};
                inc[j+J][k][h]={a,b,error(b),error(a)};
            }
        }
    }
    Pos turn(Pos v,int l) const {
        int h=(v.k+l)%6;
        Offset q=inc[v.j+J][v.k][h],z=v.z;
        return {{z.a+q.a,z.b+q.b,z.e+q.e,z.f+q.f},v.j,h};
    }
    // -1: strictly outside; 1: strictly inside; 0: unknown.
    int locate(Pos v) const {
        I a=v.z.a,b=v.z.b,e=v.z.e,f=v.z.f;
        if(s.phase) {
            I de=up((abs(b)+f)*theta)+up((abs(a)+e)*theta2,2*U);
            I df=up((abs(a)+e)*theta)+up((abs(b)+f)*theta2,2*U);
            e+=de; f+=df;
        }
        a-=s.depth;
        I lo=a-e,hi=a+e,bl=max(I(0),abs(b)-f),bh=abs(b)+f;
        I al=max(I(0),abs(a)-e),ah=abs(a)+e;
        if(lo*U+cmin*((al*al+bl*bl)/(2*U))>0)return -1;
        if((hi+rmax)*U+cmax*up(ah*ah+bh*bh,2*U)<0)return 1;
        if(!s.phase)return 0;
        if(ng)return ng->locate(v.k,lo,hi,b-f,b+f,cmin,cmax,x);
        // At an exact vertex seed, k gives the distance to a nearest normal.
        static constexpr I coeff[]={0,5,8,9,8,5};
        I frac=coeff[v.k];
        I lower=max(I(0),frac*U/9-x2);
        if(lo*U-up(abs(lo)*x2,2)-bh*x+rmin*lower>0)return -1;
        if(hi>=0||U*U+lo*cmax<U*U/2)return 0;
        I psi=x+up(2*cmax*bh);
        return hi*U+up(abs(hi)*up(psi*psi),2)+bh*psi+up(rmax*frac*U,9)<0?1:0;
    }
    unsigned six(Pos v,int d) {
        if(d==1) {
            unsigned out=0;
            for(int k=1;k<6;k++)if(locate(turn(v,k))<0)out|=1u<<k;
            return g.edge[out];
        }
        unsigned rem=65535;
        for(int k:{1,5,2,4,3}) {
            unsigned m=chain(turn(v,k),d-1,false);
            rem&=g.allow[k][m];
            if(!rem)break;
        }
        return g.output(rem);
    }
    unsigned chain(Pos v,int d,bool root) {
        ++visits;
        int status=locate(v);
        if(status<0)return 1;
        unsigned p=15,q=15;
        for(int i=-s.width;i<0;i++) {
            p=g.hop[p][six({v.z,v.j+i,v.k},d)];
            if(!p)return !status;
        }
        for(int i=s.width;i>0;i--) {
            q=g.hop[q][Logic::flip(six({v.z,v.j+i,v.k},d))];
            if(!q)return !status;
        }
        unsigned m=g.join[p][q]|!status;
        if(!root||!m)return m;
        return m&six(v,d);
    }
    bool excludes(Seed seed) {
        prepare(seed);visits=0;
        return !chain({{0,0,0,0},0,0},seed.levels,true);
    }
};
