// Triple C3 at O, pair a(Q-x), b(Q-x), s=ord(b/a) >= 4, (s,3)=1.
// s=0 is the joint check for every s>=16. A point belongs to the parent
// iff its P bit is 1; known P=1 at the root by a limit from the interior.
#include "balls.hpp"
#include <cstdio>
#include <ctime>
#include <vector>
#include <string>
using namespace nine;
using namespace std;
struct Range {
    I l,h;
    I mid()const{return (h+l)/2;}
    I dev()const{return max(h-mid(),mid()-l);}
    D angle()const{return unit(mid(),dev());}
};
struct Box {Range x,a,v;};
struct Work:Polygon {
    D t[3],u[2],v;
    I rad,br;
    int s=0,depmax=5,stop=80;
    static constexpr int M[3]={170,204,240};
    static int flip(int r){
        r=(r&0x55)*2+(r&0xaa)/2;
        r=(r&0x33)*4+(r&0xcc)/4;
        return (r&15)*16+r/16;
    }
    void setup(Box b){
        D x={b.x.mid(),0,b.x.dev()};
        for(int i=0;i<3;++i)t[i]=x.rot(V[(9-3*i)%9]);
        u[0]=b.a.angle();v=b.v.angle();
        u[1]=unit(b.a.mid()+b.v.mid(),b.a.dev()+b.v.dev());
        I a=b.x.l;
        rad=H-a/2-3*a*a/(8*H);
        int coef=s==0?92:s==4?50:70;
        br=min({rad,(944*H+999)/1000,H-coef*a/100});
    }
    int init(D z)const{
        if(z.beyond(rad)||p(z.rot(u[0]))==1||p(z.rot(u[1]))==1)return 1;
        int r=z.beyond(br)?129:255;
        for(int k=0;k<3;k++)if(p(z+t[k])==1)r&=~M[k];
        return r;
    }
    int B(D z,int dep,int from,int demand)const{
        int r=demand&init(z);
        if(!dep||!r)return r;
        for(int i=0;i<5;i++)if(i!=from){
            if(i<3){
                if((r&M[i])&&!Y(z+t[i],dep-1,i,1))r&=~M[i];
                if((r&~M[i])&&!Y(z+t[i],dep-1,i,0))r&=M[i];
            }else{
                D y=z.rot(u[i-3]);
                int pv=p(y);
                bool zero=(r&1)&&((pv&1)||Y(y,dep-1,i,1));
                int m=0;
                if((!zero||(r&254))&&(pv&2)){
                    int a=B(z.rot(i==3?v.conj():v),dep-1,7-i,flip(r));
                    if(a&&Y(y,dep-1,i,0))m=flip(a);
                }
                r&=m|int(zero);
            }
            if(!r)break;
        }
        return r;
    }
    // from<3 fixes B_from(y-t_from), from>=3 fixes Y(y).
    bool Y(D y,int dep,int from,int value)const{
        int pv=p(y);
        if(pv==1)return !value;
        int lo=from<3?value:0,hi=lo;
        for(int k=0;k<3;k++)if(from!=k){
            int a=B(y-t[k],max(0,dep-1),k,255);
            if(!a)return false;
            lo+=!(a&~M[k]);hi+=bool(a&M[k]);
        }
        if(lo>1)return false;
        if(from>=3)return lo<=value&&value<=hi;
        if(!dep)return true;
        if((hi||(pv&1))&&B(y.rot(u[0].conj()),dep-1,3,1)
                  &&B(y.rot(u[1].conj()),dep-1,4,1))return true;
        if(!lo){
            int a=B(y.rot(u[0].conj()),dep-1,3,255);
            if(a&&B(y.rot(u[1].conj()),dep-1,4,flip(a)))return true;
        }
        return false;
    }
    bool fit(D y,int dep)const{
        int lo=0,hi=0;
        for(int k=0;k<3;k++){
            int a=B(y-t[k],dep,k,255);
            if(!a)return false;
            lo+=!(a&~M[k]);hi+=bool(a&M[k]);
        }
        if(lo>1)return false;
        int a=B(y.rot(u[0].conj()),dep,3,255);
        if(!a)return false;
        int b=B(y.rot(u[1].conj()),dep,4,255);
        return (hi&&(a&b&1))||(!lo&&(a&flip(b)));
    }
    I nodes=0,closed[20]={},fail=0;
    int maxdepth=0;
    vector<D> roots;
    Work(){
        for(int k:{0,8,4,12,2,14,6,10,1,15,3,13,5,11,7,9})
            for(int j=0;j<3;j++)roots.push_back(edge(j,k,16));
    }
    int test(Box b){
        setup(b);
        for(int j:{1,8,0})if(init(V[j]-t[0])==1)return 0;
        I w=max({b.x.dev(),b.a.dev(),b.v.dev()});
        if(w>H/30)return -1;
        for(int d:{0,3,4,5,6,7,8}){
            if(d>depmax|| (d>=3&&w>H/100)||(d>=4&&w>H/400)
               ||(d>=5&&w>H/1400)||(d>=6&&w>H/5000)||(d>=7&&w>H/16000))break;
            int nr=d==0?12:w>H/900?6:w>H/5000?18:48;
            for(int j=0;j<nr;j++)if(!fit(roots[j],d))return d+1;
        }
        return -1;
    }
    void visit(Box b,int depth=0){
        ++nodes;
        maxdepth=max(maxdepth,depth);
        int k=test(b);
        if(k>=0){++closed[k];return;}
        Range *sel=&b.x;
        if(b.a.dev()>sel->dev())sel=&b.a;
        if(b.v.dev()>sel->dev())sel=&b.v;
        if(sel->dev()<=1||depth>=stop){
            if(fail++<10){
                printf("UNRESOLVED x=%lld:%lld a=%lld:%lld v=%lld:%lld\n",
                  (long long)b.x.l,(long long)b.x.h,(long long)b.a.l,(long long)b.a.h,
                  (long long)b.v.l,(long long)b.v.h);
                fflush(stdout);
            }
            if(fail>=10)throw runtime_error("unresolved");
            return;
        }
        I end=sel->h,mid=sel->mid();
        sel->h=mid;visit(b,depth+1);
        sel->l=mid;sel->h=end;visit(b,depth+1);
    }
};
int main(int argc,char**argv){
    check(argc>=2);
    Work w;w.s=atoi(argv[1]);
    check(w.s==4||w.s==8||w.s==10||w.s==14||w.s==0);
    int part=argc>=3?atoi(argv[2]):0, num=argc>=4?atoi(argv[3]):1;
    if(argc>=5)w.depmax=atoi(argv[4]);
    if(argc>=6)w.stop=atoi(argv[5]);
    check(part>=0&&part<num&&num<=4096&&w.depmax<=8);
    // Slabs ordered by x. The analytic argument covers 0 < x <= 1/1024.
    I lo=H/1024,hi=(2*H+4)/5;
    Range x={lo+(hi-lo)*part/num,lo+(hi-lo)*(part+1)/num};
    Range a={-H/2,5*H/2};
    if(!w.s)w.visit({x,a,{0,9*H/2}});
    else for(int k=1;k<w.s/2;++k){
        int j=1;
        for(int d=2;d<=w.s;d++)if(w.s%d==0&&k%d==0)j=0;
        if(j)w.visit({x,a,{9*H*k/w.s,(9*H*k+w.s-1)/w.s}});
    }
    printf("s=%d part=%d/%d nodes=%lld maxdepth=%d closed=",w.s,part,num,(long long)w.nodes,w.maxdepth);
    for(int k=0;k<10;k++)printf("%s%lld",k?",":"",(long long)w.closed[k]);
    printf(" unresolved=%lld cpu=%.3f\n",(long long)w.fail,double(clock())/CLOCKS_PER_SEC);
    return w.fail!=0;
}
