// Exact angular and centroid tests for the four order-42 profiles.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using I=long long;
constexpr I S=10000000;
struct C {
    I x,y;
    C operator+(C b) const {return {x+b.x,y+b.y};}
    C operator-(C b) const {return {x-b.x,y-b.y};}
    C operator*(C b) const {return {(x*b.x-y*b.y)/S,(x*b.y+y*b.x)/S};}
    bool outside(I d) const {return x*x+y*y>d*d;}
};
C U[42];
C rot(int j) {return U[(j%42+42)%42];}
struct Proof {
    I A,B,R,D,c1,c2,c3;
    int V=0,L=0;
    C centers[2]={};
    I err=0;
    vector<C> pts={};
    I counts[13]={};
    // A and B bound 2 cos(60-alpha) and 2 sin(60-alpha), scaled by 1000.
    bool forced(C p,I t) {
        return 1000*(p.x+2*t)+1733*abs(p.y)<0
            && A*(p.x+S)-B*abs(p.y)>1000*(S+2*t)
            && 1732*(p.x+2*S)-1000*abs(p.y)>2000*(D+t);
    }
    bool possible(C p,I t,int j) {
        if(1000*(p.x-2*t)+1732*abs(p.y)>0||p.outside(D+t))return false;
        C y[2]={p+centers[0],p+centers[1]};
        for(C x:y)if(x.outside(R+t+err))return false;
        for(int g:{0,14,-14})
            if((y[0]-rot(g+L)*y[1]).outside(D+2*(t+err)+4))return false;
        I a=t+2*err+4;
        for(int i=0;i<2;i++) {
            int l=i?L:-L;
            C c=centers[i],f=centers[1-i];
            if(forced(rot(l)*y[i]-f,a))return false;
            for(int s:{-V,V}) {
                if(forced(rot(s)*y[i]-c,a)||forced(rot(l+s)*y[i]-f,a))return false;
                if(!y[i].outside(5020000+t+err))continue;
                for(int g:{s-14,s+14}) {
                    C q=rot(g);
                    I b=min(2*S,abs(q.x-S)+abs(q.y)+2);
                    I d=t+(err*b+S-1)/S+4;
                    if(forced(q*y[i]-c,d)||forced(rot(g+l)*y[i]-f,a))return false;
                }
            }
        }
        if(!j)return true;
        for(int i=0;i<2;i++){
            auto inU=[&](int g){
                return possible(rot(g)*y[i]-centers[i],a,j-1)||
                    possible(rot(g+(i?L:-L))*y[i]-centers[1-i],a,j-1);
            };
            for(int g:{14,-14}){
                if(inU(g))continue;
                if(y[i].outside(5020000+t+err))return false;
                for(int k=1;k<=7;k++){
                    int b=(k%2?g:0);
                    if(!inU(b+k*V)||!inU(b-k*V))return false;
                }
            }
        }
        return true;
    }
    bool visit(C z,C w,I h,int depth=0){
        counts[depth]++;
        err=(1415*h+999)/1000;centers[0]=z;centers[1]=w;
        if(z.outside(R+err)||w.outside(R+err))return true;
        C k=rot(L)+C{S,0};
        C F=z+rot(L)*w;
        C t=C{k.x,-k.y}*F;
        I radius=4*err+20;
        I hmin=max<I>(0,k.x-2);
        // Re(t) = -|1+r|^2 Re(centroid), and |1+r|^2=2(1+Re r).
        if(t.x+radius<754*hmin/1000||
           1732*abs(t.y)-1000*t.x>2000*radius)return true;
        auto low=[](C p,I e){
            I x=max<I>(0,abs(p.x)-e),y=max<I>(0,abs(p.y)-e);
            return x*x+y*y;
        };
        if(12*low(k-F,2*err+6)+16*low(z-w,2*err)>14*(k.x+2)*S)return true;
        int d=min(2,max(0,depth-3));
        for(int j=0;j<=d;j++)for(C p:pts)if(!possible(p,0,j))return true;
        if(depth==11) {
            printf("Unresolved at %lld %lld %lld %lld\n",z.x,z.y,w.x,w.y);
            return false;
        }
        h/=2;
        for(I i:{-h,h})for(I j:{-h,h})for(I k0:{-h,h})for(I l:{-h,h})
            if(!visit(z+C{i,j},w+C{k0,l},h,depth+1))return false;
        return true;
    }
    bool run(int v,int l){
        V=v; L=l;
        pts={{0,0},{-c1,0},{-c1/2,0},{-c2,c3},{-c2,-c3}};
        for(int j:{1,3,6,9})for(int d:{0,8,-8})pts.push_back({-c2*j/10,c3*j*d/100});
        for(C p:pts)assert((!p.x&&!p.y)||forced(p,0));
        bool ok=visit({0,0},{0,0},1<<24);
        printf("v=%d r=%d %s",v,l,ok?"closed":"open");
        for(I n:counts)printf(" %lld",n);
        puts("");fflush(stdout);
        return ok;
    }
};
int main(){
    for(C &u:U)if(scanf("%lld%lld",&u.x,&u.y)!=2||u.outside(S))return 1;
    int bad=0;
    for(int j:{1,3,5}){
        I A,B,R,D;
        if(scanf("%lld%lld%lld%lld",&A,&B,&R,&D)!=4)return 1;
        I p=j==1?3930000:j==3?4750000:1960000;
        I x=j==1?2820000:j==3?4030000:1140000;
        I y=j==1?1620000:j==3?2320000:655000;
        for(int k:{3,5}){
            Proof test{A,B,R,D,p,x,y};
            bad+=!test.run(3*j,(3*j*k)%42);
        }
    }
    return bad?1:0;
}
