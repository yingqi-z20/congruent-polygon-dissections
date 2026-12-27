// Necessary conditions for the four placements inside the central disk.
// See low.md for the geometric bounds and the rounding conventions.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using I=long long;
using Mask=uint64_t;
constexpr I S=1<<20,R=1816186,IN=255852;
constexpr int D=32,M=192,N=M*D;
static_assert(R*R<3*S*S && (R+1)*(R+1)>3*S*S && 3*IN<R-S);
struct C{
    I x,y;
    C operator+(C z)const{return {x+z.x,y+z.y};}
    C operator-(C z)const{return {x-z.x,y-z.y};}
    C operator-()const{return {-x,-y};}
    C operator*(C z)const{return {(x*z.x-y*z.y)/S,(x*z.y+y*z.x)/S};}
    C conj()const{return {x,-y};}
    I sq()const{return x*x+y*y;}
    bool out(I r)const{return sq()>r*r;}
    bool inside(I r)const{return r>0&&sq()<r*r;}
    I size()const{
        I a=abs(x),b=abs(y);
        I v=max(a,b)+(min(a,b)+1)/2;
        if(!v)return 0;
        for(int j=0;j<2;j++)v=(v*v+sq()+2*v-1)/(2*v);
        return v;
    }
};
constexpr C apex{R,0}, tip{R/2,S/2};
C rot[N];
I rate[N];
int mod(int n){return (n+N*4)%N;}
I mul(I x,I y){return (x*y+S-1)/S;}
bool forced(C p,I t){
    return S*(p.x+2*t)+(R+1)*abs(p.y)<0&&2*(p.x-t)+R>0&&
           (p+apex).out(S+t+1);
}
struct Pair {Mask first,second;bool valid;};
struct Search {
    I T=34315,half=0; // maximum angle error between two slots and half-side of a center box
    vector<C> roots;
    C z[2];
    I err;
    int pos[4];
    Mask allowed[2][M],target;
    Pair pair[2][2][M];
    bool side;
    I nodes[7]={},tried[7]={},live[7]={},assignments[7]={};
    bool legal(C p,I t)const{
        return S*(p.x-2*t)+R*abs(p.y)<=0&&!p.out(2*S+t)&&
           (2*(p.x+t)+R+1>=0||!(p+apex).out(S+t+1))&&
           !(p+z[0]).out(S+t+err)&&!(p+z[1]).out(S+t+err);
    }
    // Interior intersections of triangles obtained by taking different
    // tangent lines to the unit disk at the clipped corner.
    struct Plane{C n;I b;};
    static constexpr int nk=5;
    Plane cut[nk];
    C verts[nk][2];
    void clips(){
        for(int i=0;i<nk;i++){
            C n=rot[mod((i-2)*8*D)];
            I b=(n.x*R/S)-S-16;
            cut[i]={-n,b};
            for(int j=0;j<2;j++){
                C unit=j?tip:tip.conj();
                I den=unit.x*n.x+unit.y*n.y;
                assert(den>S*b+2*S);
                I f=S*S*b/den;
                verts[i][j]={-unit.x*f/S,-unit.y*f/S};
            }
        }
    }
    unsigned separated(int a,int i,int j,I ang)const{
        C Q=rot[a];
        unsigned res=0;
        for(int side=0;side<2+nk;side++){
            C n=side<2?C{S/2,side?R/2:-R/2}:cut[side-2].n;
            C h=Q.conj()*n,H=i==j?h-n:h;
            I t=mul(half,abs(H.x)+abs(H.y)+(i==j?0:abs(n.x)+abs(n.y))+10);
            I off=(side<2?0:cut[side-2].b)+(n.x*z[j].x+n.y*z[j].y)/S;
            auto poss=[&](C p){
                C x=p+z[i];
                I at=mul((abs(h.x*x.y-h.y*x.x)+S-1)/S+err,ang)+mul(mul(ang,ang),S/2);
                return (x.x*h.x+x.y*h.y)/S+t+at+48>=off;
            };
            if(!poss({0,0}))continue;
            for(int k=0;k<nk;k++)if(poss(verts[k][0])&&poss(verts[k][1])){
               if(side<2)res|=31u<<(5*k);
               else res|=1u<<(5*k+side-2);
            }
        }
        return res;
    }
    bool apart(int a,int i,int j,I ang)const{
        unsigned p=separated(mod(-a),i,j,ang);
        if(p==33554431)return true;
        unsigned q=separated(a,j,i,ang);
        for(int k=0;k<nk;k++)for(int l=0;l<nk;l++)
            if(((p>>(k*5+l))|(q>>(l*5+k)))%2==0)return false;
        return true;
    }
    void init(){
        clips();
        roots={{0,0},-tip,-tip.conj(),{S-R,0}};
        for(I j:{50,40,20,70})roots.push_back({-j*S/100,0});
        for(I j:{13,33,55,75,88,96})for(C p:{tip,tip.conj()})
            roots.push_back({-j*p.x/100,-j*p.y/100});
        for(I j:{5,8})for(C p:{tip,tip.conj()}){
            C x{-73*j*p.x/1000-S/5,-73*j*p.y/1000};
            assert(forced(x,3));
            roots.push_back(x);
        }
        target=(Mask(1)<<(2*roots.size()))-1;
    }
    // One orientation shared by all four slots relative to the triangle.
    bool within(int i,int a)const{
        for(C p:{C{0,0},-tip,-tip.conj()})for(int g:{0,64,128}){
            C u=rot[D*((a+g)%M)]*(z[i]+p);
            if(2*(u.x+err+T+7)+R+1<0)return false;
        }
        return true;
    }
    // Project all necessary points in slot i onto a possible target j.
    // Each bit records a root and one of its two other 3-fold images.
    Mask tests(int a,int i,int j,bool same=false)const{
        Mask result=0;
        I ang=same?2:T+2;
        if(!same){
            C ci=z[i]-C{2*IN,0},cj=z[j]-C{2*IN,0};
            I t=2*err+mul(ang,min(S,ci.size()+err))+2;
            if((rot[a]*ci-cj).inside(2*IN-t))return ~Mask(0);
        }
        I e0=i==j?mul(rate[a],err):2*err;
        int b=mod(a+64*D),c=mod(a+128*D);
        I e1=i==j?mul(rate[b],err):2*err;
        I e2=i==j?mul(rate[c],err):2*err;
        int k=0;
        for(C p:roots){
            C u=p+z[i];
            I t=5+mul(ang,min(S,u.size()+err+3));
            if(!same&&forced(rot[a]*u-z[j],e0+t))return ~Mask(0);
            if(legal(rot[b]*u-z[j],e1+t))result|=Mask(1)<<k;
            if(legal(rot[c]*u-z[j],e2+t))result|=Mask(2)<<k;
            k+=2;
        }
        return result;
    }
    // Extra guaranteed triangle when both ratios are close to half-turns.
    I bonus=0;
    bool blocked(C p,I t)const{
        return forced(p,t)||(S*(p.x+2*t)+(R+1)*abs(p.y)<0&&p.x-t+bonus>0);
    }
    void extra(){
        bonus=R/2-max((rot[pos[1]]+C{S,0}).size()+(T+1)/2,(rot[mod(pos[3]-pos[2])]+C{S,0}).size()+T)-32;
        if(bonus>R-S){
            cut[2]={C{-S,0},bonus};
            for(int i=0;i<2;i++)verts[2][i]={-bonus,(i?-1:1)*bonus*S/R};
        }else{
            cut[2]={C{-S,0},R-S-16};
            for(int i=0;i<2;i++)verts[2][i]={-R+S+16,(i?-1:1)*(R-S-16)*S/R};
        }
    }
    bool point(C p,I t,int depth)const{
        if(!legal(p,t))return false;
        for(int i=0;i<4;i++){
            C y=p+z[i/2];
            for(int j=0;j<4;j++)if(i!=j){
                int a=mod(pos[i]-pos[j]);
                I shift=(i/2==j/2)?mul(err,rate[a]):2*err;
                if(blocked(rot[a]*y-z[j/2],t+shift+(i&&j?T:(T+1)/2)+4))return false;
            }
        }
        if(!depth)return true;
        for(int i=0;i<4;i++)for(int g:{64*D,128*D}){
            C y=p+z[i/2];bool ok=false;
            for(int j=0;j<4&&!ok;j++){
                int a=mod(g+pos[i]-pos[j]);
                I shift=(i/2==j/2)?mul(err,rate[a]):2*err;
                ok=point(rot[a]*y-z[j/2],t+shift+(i==j?0:(i&&j?T:(T+1)/2))+4,depth-1);
            }
            if(!ok)return false;
        }
        return true;
    }
    // Bounds on the centroid, including when the rotation sum is small.
    bool small()const{
        C u=rot[0]+rot[pos[1]],v=rot[pos[2]]+rot[pos[3]];
        C K=u+v;
        I h=(T+1)/2+2,ek=3*h,n=K.size();
        if(n<=ek)return true;
        C m{(z[0].x+z[1].x)/2,(z[0].y+z[1].y)/2};
        C L=u*(z[0]-m)+v*(z[1]-m),H=K.conj()*L;
        I el=mul(u.size()+v.size(),err)+mul((z[0]-m).size()+err,h)+mul((z[1]-m).size()+err,2*h)+4;
        I eh=mul(K.size(),el)+mul(L.size()+el,ek)+2;
        I kmin=max<I>(0,(K.sq()-2*n*ek+ek*ek)/S);
        I kmax=(K.sq()+2*n*ek+ek*ek+S-1)/S;
        auto bound=[&](I a,I b){return S*(a+eh)>=(b>0?kmin:kmax)*b;};
        if(!bound(H.x,654*S/1000-m.x)||!bound(-H.x,m.x-1089*S/1000))return false;
        if(!bound(H.y,-276*S/1000-m.y)||!bound(-H.y,m.y-276*S/1000))return false;
        I a=(H.y*R)/S,b=m.y*R/S;
        if(S*(H.x-a+2*eh+128)<(316*S/1000-m.x+b)*((316*S/1000-m.x+b)>0?kmin:kmax))return false;
        if(S*(H.x+a+2*eh+128)<(316*S/1000-m.x-b)*((316*S/1000-m.x-b)>0?kmin:kmax))return false;
        return true;
    }
    bool centers(C x,C y)const{
        for(C c:z){
            if(c.out(S+err)||(c-tip).out(S+err+2)||(c-tip.conj()).out(S+err+2))return false;
            if(forced(-c,err))return false;
        }
        if((x-apex).out(S+err+1))return false;
        if(side)return !(y-apex).inside(S-err-1)&&!(x-y).out(S+2*err);
        return !(y-apex).out(S+err+1)&&x.x+2*half>=y.x;
    }
    I vis2[20]{},ok2[20]{},ok3[20]{},ok4[20]{},ok5[20]{};
    bool refine(C x,C y,I h,int a,int u,int v,int k,int level){
        vis2[level]++;
        z[0]=x;z[1]=y;half=h;err=(1415*h+999)/1000;
        T=(34315*k+D-1)/D;
        if(!centers(x,y))return false;
        pos[1]=mod(a);pos[2]=mod(u);pos[3]=mod(v);
        if(!small())return false;
        ok2[level]++;extra();
        for(int i=0;i<2;i++){
            I errors=min((z[i]-tip).size(),(z[i]-tip.conj()).size())+err+5;
            if(errors+(R/2-bonus)<S/47)return false;
        }
        for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)
            if(!apart(mod(pos[j]-pos[i]),i/2,j/2,(i?T:(T+1)/2)+2))return false;
        ok3[level]++;
        for(C p:roots)if(!point(p,3,0))return false;
        ok4[level]++;
        if(!point(-z[0],err,1)&&(side||(!point(-apex,1,1)&&!point(-z[1],err,1))))return false;
        for(C p:roots)if(!point(p,3,1))return false;
        if(bonus>R-S){
            for(I j:{0,1,-1,2,-2,3,-3,4,-4,5,-5})
                if(!point({-bonus,j*bonus*S/(5*R)},3,1))return false;
        }
        ok5[level]++;
        if(k<=2){
            printf("Open k=%d z=(%lld,%lld) w=(%lld,%lld) a=%d u=%d v=%d\n",k,x.x,x.y,y.x,y.y,a,u,v);
            return true;
        }
        h/=2;k/=2;
        for(int j=0;j<128;j++){
            C x1=x+C{(j&1)?h:-h,(j&2)?h:-h},y1=y+C{(j&4)?h:-h,(j&8)?h:-h};
            int a1=a+((j&16)?k/2:-k/2),u1=u+((j&32)?k/2:-k/2),v1=v+((j&64)?k/2:-k/2);
            if(refine(x1,y1,h,a1,u1,v1,k,level+1))return true;
        }
        return false;
    }

    // 192 coarse angle bins. Each carries four further binary subdivisions.
    static int shortmod(int a){return (a+M)%M;}
    struct Cell {int a,u,v;};
    vector<Cell> remaining;
    bool coarse(int d){
        T=34315;bonus=0;clips();remaining.clear();
        Mask id[2];
        for(int i=0;i<2;i++){
            Mask m=0;
            for(int a=0;a<64;a++)if(within(i,a))m|=Mask(1)<<a;
            if(!m)return false;
            for(int a=0;a<M;a++){
                allowed[i][a]=m;
                m=(m>>1)|((m&1)<<63);
            }
            id[i]=tests(0,i,i,true);
        }
        for(int i=0;i<2;i++)for(int j=i;j<2;j++)for(int a=0;a<M;a++){
            pair[i][j][a].valid=false;
            if(!apart(a*D,i,j,T+2))continue;
            Mask p=tests(shortmod(-a)*D,i,j),q=tests(a*D,j,i);
            pair[i][j][a]={p,q,p!=~Mask(0)&&q!=~Mask(0)};
        }
        for(int a=M/6;a<=M/2;a++){
            Pair z0=pair[0][0][a];
            if(!z0.valid)continue;
            Mask shared=allowed[0][0]&allowed[0][a];
            if(!shared)continue;
            for(int u=0;u<M;u++){
                Pair u0=pair[0][1][u],u1=pair[0][1][shortmod(u-a)];
                if(!u0.valid||!u1.valid||!(shared&allowed[1][u]))continue;
                Mask m0=z0.first|id[0]|u0.first,m1=z0.second|id[0]|u1.first;
                Mask m2=id[1]|u0.second|u1.second;
                for(int b=side?0:M/6;b<=M/2;b++){
                    Pair z1=pair[1][1][b];
                    if(!z1.valid||(m2|z1.first)!=target)continue;
                    int v=shortmod(u+b);
                    Pair v0=pair[0][1][v],v1=pair[0][1][shortmod(v-a)];
                    if(!v0.valid||!v1.valid||!(shared&allowed[1][u]&allowed[1][v]))continue;
                    if((m0|v0.first)!=target||(m1|v1.first)!=target||
                       (id[1]|v0.second|v1.second|z1.second)!=target)continue;
                    pos[0]=0;pos[1]=a*D;pos[2]=u*D;pos[3]=v*D;
                    if(!small())continue;
                    if(!apart(a*D,0,0,(T+1)/2+2)||!apart(u*D,0,1,(T+1)/2+2)||!apart(v*D,0,1,(T+1)/2+2))continue;
                    assignments[d]++;
                    if(d<6)return true;
                    if(!point(-z[0],err,1)&&(side||(!point(-apex,1,1)&&!point(-z[1],err,1))))continue;
                    bool good=true;
                    for(C p:roots)if(!point(p,3,1)){good=false;break;}
                    if(good)remaining.push_back({a*D,u*D,v*D});
                }
            }
        }
        return !remaining.empty();
    }
    bool visit(C x,C y,I h,int d){
        nodes[d]++;z[0]=x;z[1]=y;half=h;err=(1415*h+999)/1000;
        if(!centers(x,y))return true;
        tried[d]++;
        if(d>=5){
            if(!coarse(d))return true;
            live[d]++;
        }
        if(d==6){
            for(Cell w:remaining)if(refine(x,y,h,w.a,w.u,w.v,D,0))return false;
            return true;
        }
        h/=2;
        for(I a:{-h,h})for(I b:{-h,h})for(I c:{-h,h})for(I e:{-h,h})
            if(!visit(x+C{a,b},y+C{c,e},h,d+1))return false;
        return true;
    }
    bool run(bool branch){
        side=branch;init();bool ok=true;
        for(I t:{-S/4,S/4}){
            if(side){
                for(I a:{S/4,3*S/4})if(!visit({7*S/8,S/4},{a,t},S/4,2)){ok=false;break;}
            }else if(!visit({7*S/8,S/4},{7*S/8,t},S/4,2)){ok=false;break;}
            if(!ok)break;
        }
        for(int i=2;i<=6;i++)printf("%s %d %lld %lld %lld %lld\n",side?"side":"both",i,
              nodes[i],tried[i],assignments[i],live[i]);
        for(int i=0;i<=4;i++)printf("fine %d %lld %lld %lld %lld %lld\n",i,
              vis2[i],ok2[i],ok3[i],ok4[i],ok5[i]);
        fflush(stdout);return ok;
    }
};
int main(){
    for(int i=0;i<N;i++){
        if(scanf("%lld%lld",&rot[i].x,&rot[i].y)!=2||rot[i].out(S))return 2;
        rate[i]=(rot[i]-C{S,0}).size();
    }
    for(bool side:{false,true}){
        Search proof{};
        if(!proof.run(side))return 1;
    }
    puts("Closed both cases");
}
