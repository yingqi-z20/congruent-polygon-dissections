// Necessary orbit and centroid conditions for the two remaining pairs.
// All distances are scaled by S. See ratios.md for rounding bounds.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using I=long long;
constexpr I S=1000000;
constexpr int MAXN=64,MAXDEPTH=13;
struct C {
    I x,y;
    C operator+(C z)const{return {x+z.x,y+z.y};}
    C operator-(C z)const{return {x-z.x,y-z.y};}
    C operator*(C z)const{return {(x*z.x-y*z.y)/S,(x*z.y+y*z.x)/S};}
    C conj()const{return {x,-y};}
    I sq()const{return x*x+y*y;}
    bool out(I d)const{return sq()>d*d;}
};
struct Map {
    C q;
    I b;
};
struct Segment {
    C r,K,left,right;
    I ang,ek,klow,khigh,dmin;
    Map same[6*MAXN],cross[6*MAXN];
};
struct Check {
    int n,j,k,order;
    int h[4];
    I A,B,R,D,cut,height,side;
    C unity[6*MAXN];
    vector<C> pts,extra;
    I rad,diam;
    bool common;
    C c[2];
    Segment *bin;
    I err,visited[MAXDEPTH+1]={};
    int maxdepth=11,jumps=2;
    vector<Segment> cached;
    vector<bool> ready;
    int idx(int i)const{return (i+4*order)%order;}
    bool read(){
        if(scanf("%d",&n)!=1||!n)return false;
        assert(n>0&&n<=MAXN);
        order=6*n;
        assert(scanf("%d%d%lld%lld%lld%lld%lld%lld%lld",&j,&k,&A,&B,&R,&D,&cut,&height,&side)==9);
        assert(R<S&&D<2*S);
        for(int t=0;t<order;t++)assert(scanf("%lld%lld",&unity[t].x,&unity[t].y)==2&&!unity[t].out(S));
        h[0]=-3*j;h[1]=3*j;h[2]=-3*k;h[3]=3*k;common=j==k;
        return true;
    }
    bool forced(C p,I t)const{
        if(1000*(p.x+2*t)+1733*abs(p.y)>=0||2*(p.x-t)<=-3*S)return false;
        if(A*(S+p.x)-B*abs(p.y)<=S*(S+2*t)&&!(p+C{S,0}).out(rad+t))return false;
        C q=p+C{S,0};
        return (q-unity[2*n]).out(diam+t+2)&&(q-unity[4*n]).out(diam+t+2);
    }
    void sample(){
        rad=R;diam=D;pts={{0,0}};
        auto add=[&](C p){if(forced(p,0))pts.push_back(p);else extra.push_back(p);};
        add({-height*999/1000,0});add({-height/2,0});
        for(I i:{-1,1})add({-side*999/1000,i*side*575/1000});
        for(I i:{12,35,65,90})for(I l:{0,-1,1})add({-side*i/100,l*side*i/200});
        for(I x:{130000,220000,320000,400000,450000,490000})
            for(I l:{0,-1,1})add({-x,l*x*577/1000});
    }
    void init(Segment &s,int half,I pos,I count){
        I x=2*pos+1,b=2*count;
        s.r={(half?-1:1)*S*(b*b-x*x)/(b*b+x*x),2*S*b*x/(b*b+x*x)};
        s.ang=(S+count-1)/count+2;
        s.left={unity[3*j].x,0};
        s.right=s.r*C{unity[3*k].x,0};
        s.K=s.left+s.right;
        s.ek=s.ang+6;
        s.klow=max<I>(0,s.K.sq()/S-4*s.ek);
        s.khigh=(s.K.sq()+S-1)/S+4*s.ek;
        s.dmin=max<I>(0,(s.left.sq()+s.right.sq())/S-2*s.ek);
        for(int t=0;t<order;t++){
            C u=unity[t];I x=abs(S-u.x),y=abs(u.y);
            I rate=min(2*S,max(x,y)+(min(x,y)+1)/2+3);
            s.same[t]={u,rate};
            s.cross[t]={s.r*u,0};
        }
    }
    bool point(C x,I t,int depth){
        if(1000*(x.x-2*t)+1732*abs(x.y)>0||x.out(diam+t))return false;
        C y[2]={x+c[0],x+c[1]};
        if(y[0].out(rad+t+err)||y[1].out(rad+t+err))return false;
        if(common)for(int g:{0,2*n,4*n})
            if((y[0]-bin->cross[g].q*y[1]).out(D+2*(t+err)+bin->ang+6))return false;
        auto test=[&](int i,int l,int g,int branch){
            int a=i/2,b=l/2;
            int d=idx(h[i]-h[l]+g);
            C q;I e;
            if(a==b){
                Map m=bin->same[d];q=m.q;e=t+(err*m.b+S-1)/S+4;
            }else {
                q=a?bin->cross[d].q:bin->cross[idx(-d)].q.conj();
                e=t+2*err+bin->ang+6;
            }
            C p=q*y[a]-c[b];
            return branch<0?!forced(p,e):point(p,e,branch);
        };
        for(int i=0;i<4;i++)for(int l=0;l<4;l++){
            if(i==l||(common&&(i%2)&&(l%2)))continue;
            if(!test(i,l,0,-1))return false;
        }
        if(common)for(int i:{0,2})if(y[i/2].out(cut+t+err)){
            for(int g:{2*n,4*n})for(int l:{1,3})
                if(!test(i,l,g,-1)||!test(i+1,l-1,g,-1))return false;
        }
        if(!depth)return true;
        if(common){
            for(int i:{0,2})for(int g:{2*n,4*n}){
                auto inU=[&](int a){return test(i,0,a,depth-1)||test(i,2,a,depth-1);};
                if(inU(g))continue;
                if(y[i/2].out(cut+t+err))return false;
                for(int a=1;a<n;a++)if(!inU((a%2?g:0)+(6*j*a)%order))return false;
            }
        }else{
            for(int i=0;i<4;i++)for(int g:{2*n,4*n}){
                bool ok=false;
                for(int l=0;l<4&&!ok;l++)ok=test(i,l,g,depth-1);
                if(!ok)return false;
            }
        }
        return true;
    }
    bool peak(int i,int l,I t0){
        C z=c[i/2],u=c[l/2];
        if(!z.out(max<I>(0,t0-err))||u.out(root(z.sq())+2*err))return false;
        I e=2*err+8;
        for(C m:{unity[2*n]*z,unity[4*n]*z,z.conj()}){
            if(!point(unity[2*n]*m-z,e,0)||!point(unity[4*n]*m-z,e,0))continue;
            int t=idx(h[i]-h[l]);
            C v=i>=2?bin->cross[t].q:bin->cross[idx(-t)].q.conj();
            if(point(v*m-u,e+bin->ang+2,0))return true;
        }
        return false;
    }
    static I root(I x){
        if(!x)return 0;
        I a=1LL<<((65-__builtin_clzll(x))/2);
        for(int i=0;i<4;i++)a=(a*a+x+2*a-1)/(2*a);
        return a;
    }
    bool fit(C z,C u){
        if(z.out(R+err)||u.out(R+err))return false;
        C L=bin->left*z+bin->right*u,H=bin->K.conj()*L;
        I eL=2*err+bin->ek+4,eH=2*(eL+bin->ek)+2;
        I k0=bin->klow;
        if(1000*(H.x+eH)<377*k0||1732*abs(H.y)-1000*H.x>2000*eH)return false;
        if(1000*H.x-1000*abs(H.y)+1415*eH<308*k0||
           1000*H.x-1500*abs(H.y)+1803*eH<188*k0)return false;
        auto low=[](C p,I e){
            I x=max<I>(0,abs(p.x)-e),y=max<I>(0,abs(p.y)-e);
            return x*x+y*y;
        };
        I a=low(bin->K-L,bin->ek+eL),b=low(z-u,2*err);
        if(300*a+200*(b/S)*bin->dmin>155*S*bin->khigh)return false;
        return true;
    }
    bool visit(C z,C u,I width,int depth,Segment &s,int half,int pos,int count){
        visited[depth]++;
        err=(1415*width+999)/1000;c[0]=z;c[1]=u;bin=&s;
        if(!fit(z,u))return true;
        rad=R;diam=D;
        if(common&&half&&2*pos<count){
            I t=(S*(pos+1)+count-1)/count;
            I b=(S*S+(t*t+1)/2+1732050-t)/(1732050-t);
            I delta=abs(z.x-u.x)+abs(z.y-u.y)+2*err;
            I bound=b+(b*delta+S-1)/S;
            rad=min(R,bound+(delta+1)/2);diam=min(D,2*bound);
        }
        I t0=common?cut:577351;
        I a=max(z.sq(),u.sq());
        rad=min(rad,max(t0,root(a)+err));
        diam=min(diam,2*rad);
        if(z.out(rad+err)||u.out(rad+err))return true;
        if(depth>=4&&(z.out(t0+err)||u.out(t0+err))){
            int f=(3*j%n)>n/2;
            int g=2+((3*k%n)>n/2);
            if(!peak(f,g,t0)&&!peak(g,f,t0))return true;
            if(!common&&!peak(f^1,g^1,t0)&&!peak(g^1,f^1,t0))return true;
        }
        int d=min(jumps,max(0,depth-3));
        for(int t=0;t<=d;t++)for(C p:pts)if(!point(p,0,t))return true;
        if(rad<R||diam<D)for(C p:extra)if(forced(p,0)&&!point(p,0,d))return true;
        if(depth==maxdepth){
            printf("OPEN %d %d %d at %lld %lld %lld %lld half=%d pos=%d count=%d\n",
                   n,j,k,z.x,z.y,u.x,u.y,half,pos,count);
            return false;
        }
        width/=2;
        auto children=[&](Segment &head,int i,int b){
            for(I x:{-width,width})for(I y:{-width,width})
                for(I p:{-width,width})for(I q:{-width,width})
                    if(!visit(z+C{x,y},u+C{p,q},width,depth+1,head,half,i,b))return false;
            return true;
        };
        if(depth>=4){
            for(int i:{2*pos,2*pos+1}){
                int id=2*count+i;
                if(!ready[id]){init(cached[id],half,i,count*2);ready[id]=true;}
                if(!children(cached[id],i,count*2))return false;
            }
            return true;
        }
        return children(s,pos,count);
    }
    bool run(int lo,int hi){
        sample();
        int need=(16<<(maxdepth-4));
        cached.resize(need);ready.resize(need);
        for(int i=lo;i<hi;i++){
            if(i==8)fill(ready.begin(),ready.end(),false);
            Segment s;
            init(s,i/8,i%8,8);
            if(!visit({0,0},{0,0},1<<20,0,s,i/8,i%8,8))return false;
        }
        printf("N=%d (%d,%d) %zu samples",n,j,k,pts.size());
        for(int t=0;t<=maxdepth;t++)printf(" %lld",visited[t]);
        puts("");fflush(stdout);return true;
    }
};
int main(int argc,char **argv){
    int cases=0;
    while(true){
        Check proof{};
        if(!proof.read())break;
        if(argc>=4&&(proof.n!=atoi(argv[1])||proof.j!=atoi(argv[2])||proof.k!=atoi(argv[3])))continue;
        int lo=0,hi=16;
        if(argc>=6){lo=atoi(argv[4]);hi=atoi(argv[5]);}
        assert(0<=lo&&lo<hi&&hi<=16);
        if(argc>=7)proof.maxdepth=atoi(argv[6]);
        if(argc>=8)proof.jumps=atoi(argv[7]);
        assert(proof.maxdepth<=MAXDEPTH&&proof.maxdepth>=6);
        assert(proof.jumps>=1&&proof.jumps<=3);
        if(!proof.run(lo,hi))return 1;
        cases++;
    }
    printf("Closed %d cases\n",cases);
    return cases?0:2;
}
