// Checks for the quarter-turn pairs. Units of 10^{-7} times the circumradius.
#include <cstdint>
#include <cstdlib>
#include <cassert>
#include <cstdio>
#include <algorithm>
#include <initializer_list>
using I = std::int64_t;
constexpr I S=10000000, R=7080000, D=12250000;
struct C {
    I x,y;
    C operator+(C b) const {return {x+b.x,y+b.y};}
    C operator-(C b) const {return {x-b.x,y-b.y};}
    C conj() const {return {x,-y};}
    C rot() const {return {-y,x};}
    C unrot() const {return {y,-x};}
    C operator*(C b) const {
        return {(x*b.x-y*b.y)/S,(x*b.y+y*b.x)/S};
    }
    bool exceeds(I d) const {return x*x+y*y>d*d;}
};
constexpr C OMEGA={-5000000,8660254};
constexpr C PTS[]={
    {0,0},{-1750000,0},{-3150000,1810000},{-3150000,-1810000},
    {-4200000,0},{-400000,0},{-1000000,0},{-2500000,0},
    {-400000,140000},{-400000,-140000},{-1000000,350000},{-1000000,-350000},
    {-1800000,630000},{-1800000,-630000},{-2500000,875000},{-2500000,-875000}
};
bool cap(C p,I radius) {
    return 1000*(p.x+2*radius)+1733*std::abs(p.y)<0 &&
           1732*(S+p.x)-1000*std::abs(p.y)>1000*(S+2*radius);
}
struct Search {
    C center[2],r;
    I err,ang,base,lo,hi;
    bool second;
    I rd=R,dm=D;
    bool forced(C p,I t) {
        if (cap(p,t))return true;
        return rd<R && 1000*(p.x+2*t)+1733*std::abs(p.y)<0 &&
            2*(S+p.x-t)>-S && (p+C{S,0}).exceeds(rd+t) &&
            (p+C{S,0}-OMEGA).exceeds(dm+t+1) &&
            (p+C{S,0}-OMEGA.conj()).exceeds(dm+t+1);
    }
    I n[20]={};
    I bad=0;
    int maxdepth, jumps;
    // p measures a prototype point from the apex. Its true position is
    // within distance t. The two shifted apexes are within err of center.
    bool possible(C p,I t,int depth) {
        if(1000*(p.x-2*t)+1732*std::abs(p.y)>0||p.exceeds(dm+t))return false;
        C y[2]={p+center[0],p+center[1]};
        if(y[0].exceeds(rd+t+err)||y[1].exceeds(rd+t+err))return false;
        C b=r*y[1];
        I d=D+2*(t+err)+ang+6;
        if((y[0]-b).exceeds(d)||(y[0]-OMEGA*b).exceeds(d)||
           (y[0]-OMEGA.conj()*b).exceeds(d))return false;
        C z[2]={r.conj()*y[0], b};
        // Compare with all other copies of the forced portion.
        I same=t+2*err,cross=same+ang+2;
        for(int i=0;i<2;i++) {
            C a=center[i], c=center[1-i];
            if(forced(y[i].rot()-a,same)||forced(y[i].unrot()-a,same)||
               forced(z[i]-c,cross)||forced(z[i].rot()-c,cross)||
               forced(z[i].unrot()-c,cross))return false;
        }
        if(!depth)return true;
        // If a rotated point is absent from U it forces the antipode
        // and two quarter-turn images in U. See quarter.md, section 2.
        for(int i=0;i<2;i++)for(C g:{OMEGA,OMEGA.conj()}) {
            C a=g*y[i], b0=g*z[i];
            C c=center[i],f=center[1-i];
            if(possible(a-c,same+4,depth-1))continue;
            if(possible(b0-f,cross+4,depth-1))continue;
            if(y[i].exceeds(5180000+t+err))return false;
            if(!possible(C{}-y[i]-c,same,depth-1)&&
               !possible(C{}-z[i]-f,cross,depth-1))return false;
            if(!possible(a.rot()-c,same+4,depth-1)&&
               !possible(b0.rot()-f,cross+4,depth-1))return false;
            if(!possible(a.unrot()-c,same+4,depth-1)&&
               !possible(b0.unrot()-f,cross+4,depth-1))return false;
        }
        return true;
    }
    bool visit(C z,C w,I h,int depth) {
        n[depth]++;
        err=(1415*h+999)/1000;center[0]=z;center[1]=w;
        if((z-w).exceeds(2*err+ang+((std::abs(r.y)+std::abs(S+r.x))*708+999)/1000))return true;
        // For r in the second quadrant use the two centroid inequalities.
        if(second) {
            C v=z+w,u=(z-w).rot();
            auto fails=[&](I m,I k,I norm) {
                I b=1000*v.x+m*v.y-k*S;
                I a=1000*u.x+m*u.y;
                return (a-2*norm*err)*S > std::max(lo*b,hi*b)+2*hi*norm*err;
            };
            auto low=[&](I a,I b) {
                I A=a*S+lo*b, B=a*S+hi*b;
                I y=std::max(std::min(A,B),-std::max(A,B));
                I l=std::max<I>(0,(y-2*err*(S+hi))/S);
                return l*l;
            };
            I h2=low(u.x,2*S-v.x)+low(u.y,-v.y);
            I c2=low(u.x,0)+low(u.y,0);
            if(3*h2+4*c2>7*hi*hi)return true;
            if(fails(0,755,1000)||fails(1000,617,1415)||fails(-1000,617,1415)||
               fails(1500,377,1803)||fails(-1500,377,1803)||
               fails(1732,0,2000)||fails(-1732,0,2000))return true;
        }
        // Diameter and support sharpen near a relative half-turn.
        if(base<R) {
            I len=std::abs(z.x-w.x)+std::abs(z.y-w.y)+2*err;
            I both=base+(base*len+S-1)/S;
            rd=std::min(R,both+(len+1)/2);dm=std::min(D,2*both);
        }
        int k=std::min(jumps,std::max(0,depth-3));
        for(int j=0;j<=k;j++)for(C p:PTS)
            if(!possible(p,0,j))return true;
        if(rd<R) {
            for(I i:{-3000000,-3600000,-4200000,-4700000,-5000000})for(I j:{i*577/1000,-i*577/1000}) {
                C p{i,j};if(forced(p,0)&&!possible(p,0,k))return true;
            }
        }
        if(depth==maxdepth) {
            if(!bad)printf("unresolved %lld %lld %lld %lld h=%lld\n",
                        (long long)z.x,(long long)z.y,(long long)w.x,
                        (long long)w.y,(long long)h);
            return ++bad<100;
        }
        h/=2;
        for(I i:{-h,h})for(I j:{-h,h})for(I k0:{-h,h})for(I l:{-h,h})
            if(!visit(z+C{i,j},w+C{k0,l},h,depth+1))return false;
        return true;
    }
    bool check(I i,I bins) {
        I j=2*(i%bins)+1,b=2*bins;
        r={S*(b*b-j*j)/(b*b+j*j), S*(2*j*b)/(b*b+j*j)};
        if(i>=bins)r.x=-r.x;
        ang=(R+bins-1)/bins+2;
        second=i>=bins;
        lo=S*(j-1)/b;hi=(S*(j+1)+b-1)/b;
        base=R;
        if(i>=bins&&(i-bins+1)*4<=bins)
            base=5180000+(2400000*(i-bins+1)+bins-1)/bins;
        return visit({0,0},{0,0},1<<23,0)&&!bad;
    }
};
int main(int argc,char**argv){
    for(C p:PTS)assert((p.x==0&&p.y==0)||cap(p,0));
    I bins=argc>1?atoi(argv[1]):64;
    I lo=argc>2?atoi(argv[2]):0;
    I hi=argc>3?atoi(argv[3]):2*bins;
    int maxdepth=argc>4?atoi(argv[4]):10;
    int jumps=argc>5?atoi(argv[5]):2;
    assert(bins>=16&&bins<=100000&&lo>=0&&lo<hi&&hi<=2*bins);
    assert(maxdepth>0&&maxdepth<=18&&jumps>=1&&jumps<=4);
    int bad=0;
    for(I i=lo;i<hi;i++){
        Search s{};s.maxdepth=maxdepth;s.jumps=jumps;
        bool ok=s.check(i,bins);
        printf("bin %d/%d %s",(int)i,(int)bins,ok?"closed":"open");
        for(int j=0;j<=maxdepth;j++)printf(" %lld",(long long)s.n[j]);
        puts("");fflush(stdout);
        bad+=!ok;
    }
    return bad?1:0;
}
