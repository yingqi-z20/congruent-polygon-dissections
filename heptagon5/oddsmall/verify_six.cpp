// 正多边形五等分的 六次单位根分组，整数区间排除程序。
// 连续角度 v 属于 [0,1]，转角为 pi*v。默认 n=7，分十六个闭区间检查。
// 编译要求支持 __int128 的 C++17 编译器。仅使用整数运算。
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <stdexcept>
#include <vector>
#include <deque>
#include <unordered_map>
#include <utility>

using namespace std;
using I = int64_t;
using W = __int128_t;
constexpr I U = I(1)<<30, H = I(1)<<20;
constexpr int levels = 4, maxdepth = 60;
void check(bool f){ if(!f) throw logic_error("internal limit or consistency check"); }
int mod(int j,int m){j%=m;return j<0?j+m:j;}

// 误差 <2/U，见说明文档。角为 j*pi/(6*n)。
I cosine(I j,I n){
    j=mod(j,12*n);
    if(j>6*n)j=12*n-j;
    if(j>3*n)return -cosine(6*n-j,n);
    constexpr I M=I(1)<<40;
    I y=I(W(3141592653589793LL)*j*M/(W(6000000000000000LL)*n));
    I z=I(W(y)*y/M);
    I s=M,c=M;
    for(int k=1;k<=10;k++){
        c=I(W(c)*z/(W(M)*(2*k-1)*(2*k)));
        s+=(k%2?-c:c);
    }
    return s/(M/U);
}

struct Box{ array<I,4> mid,rad; };
struct Seed{ int a; I v; }; // p=(H-4-v)/H * v_a + v/H * v_(a+1)
struct Node{
    int i=0,order=0,parent=-1,back=-1,X=0,Y=0,sx=0,sy=0,l=0;
    array<int,24> child{};
};
struct Form{
    I x=0,y=0,c=0,x1=0,y1=0,c1=0;
    int ang=0;
};
struct Proof{
    Seed p;
    int layer;
    vector<pair<int,int>> obs;
};
struct Verify{
    int n,a;
    vector<I>* co=nullptr;
    unordered_map<I,vector<I>> tables;
    vector<I> knownAngle;
    vector<int> acc;
    I last=-1,ap;
    vector<Seed> seeds;
    vector<Node> nodes;

    vector<Form> coeff;
    vector<int> type;
    vector<int> down;
    vector<array<int,24>> masks;
    int Q[12][4]={},L[6][4]={},full=0;


    deque<Proof> recent;

    I certs=0;

    int count[levels];
    I leaves=0,fail=0,bydepth[levels+1]={};


    I cs(int k,int i=0)const{
        check(i>=-levels&&i<=levels);
        return (*co)[(i+levels)*12*n+mod(k,12*n)];
    }
    int ang(int k)const{return mod(2*n*k,12*n);}
    // 表项 cs(k,i) 对应 cos(k*pi/(6*n)+i*theta)，theta 为当前角度盒的中点。
    void choose(I angle){
        if(last==angle)return;
        last=angle;
        auto& q=tables[angle];co=&q;
        if(!q.empty())return;
        q.reserve((2*levels+1)*12*n);
        for(int i=-levels;i<=levels;i++)for(int j=0;j<12*n;j++){
            I l=(j*H+I(i)*6*n*angle)%(12*n*H);
            if(l<0)l+=12*n*H;
            q.push_back(cosine(l,n*H));
        }
    }
    int slot(int i,int k)const{return 6*i+k;}
    int flip(int j)const{return (j+12)%24;}
    Verify(int n,int a):n(n),a(a){
        check(n>=5&&n<=50&&a>=0&&a<=17);
        choose(0);ap=cs(6);
        for(I v:{I(0),H/2-2,H/4-1})for(int j=0;j<=n/2;j++)seeds.push_back({j,v});
        for(int i:{1,3,5,6,7,9,11,13,15})for(int j=0;j<=n/2;j++)seeds.push_back({j,(H-4)*i/16});
        // 从同一张方程表展开有限树。除父子间的同一条边外不作任何顶点合并。
        nodes.push_back(Node{});
        for(int j=0;j<int(nodes.size());j++){
            Node t=nodes[j];count[t.order]=j+1;
            if(t.order+1==levels)continue;
            for(int k=0;k<24;k++)if(k!=t.back){
                int kind=k/6;
                Node h;
                h.order=t.order+1;h.parent=j;h.back=flip(k);
                h.i=t.i+((kind==0||kind==3)?1:-1);
                h.X=h.Y=-ang(k%6);h.l=kind<2?h.i:t.i;
                h.sx=kind<2?1:-1;
                h.sy=h.sx*((kind==0||kind==2)?1:-1);
                nodes[j].child[k]=nodes.size();nodes.push_back(h);
            }
        }
        int N=nodes.size();
        type.resize(6*N,2);down.resize(N);masks.resize(N);
        for(int j=0;j<N;j++){
            Node &t=nodes[j];
            for(int k=0;k<6;k++){
                int a2=0;
                for(int q=j;q;q=nodes[q].parent){
                    int h=t.i-nodes[q].l;
                    a2+=h*h;
                }
                acc.push_back(a2);
                knownAngle.push_back(-1);
                coeff.resize(coeff.size()+n);
            }
        }
        // 枚举六个方向与两种符号的所有局部赋值。中间一份可以正向或反向。
        int bit=1;
        for(int mask=0;mask<4096;mask++){
            auto q=[&](int k,int t){return (mask>>(mod(k,6)+6*t))&1;};
            int previous=-1;
            for(int change=0;change<2;change++){
                bool valid=true;int out=0;
                for(int k=0;k<6;k++){
                    int a=q(k-1,0)+q(k+1,0)+q(k,change);
                    int b=q(k-1,1)+q(k+1,1)+q(k,!change);
                    if(a>1||a!=b){valid=false;break;}
                    out|=a<<k;
                }
                if(!valid||out==previous)continue;
                previous=out;
                for(int k=0;k<12;k++){
                    Q[k][1+((mask>>k)&1)]|=bit;
                    Q[k][3]|=bit;
                }
                for(int k=0;k<6;k++){
                    L[k][1+((out>>k)&1)]|=bit;
                    L[k][3]|=bit;
                }
                full|=bit;check(bit<(1<<29));bit*=2;
            }
        }
        check(full==(1<<22)-1);
    }

    void prepare(int j){
        if(knownAngle[j]==last)return;
        knownAngle[j]=last;
        int h=j/6,k=j%6,i=nodes[h].i;
        for(int l=0;l<n;l++){
            int normal=12*l+6;
            int u=ang(k)-normal;
            Form f;f.c=cs(normal)-cs(u,i);f.c1=-i*cs(u+3*n,i);f.ang=u;
            for(int q=h;q;q=nodes[q].parent){
                auto& r=nodes[q];int m=i-r.l;
                I c=cs(u+r.X,m),s=cs(u+r.Y+3*n,m);
                f.x+=r.sx*c;f.x1+=r.sx*m*s;
                f.y+=r.sy*s;f.y1-=r.sy*m*c;
            }
            coeff[j*n+l]=f;
        }
    }
    // 第四坐标 a 属于 [0,1]，对应的角为 pi*a。使用 Taylor 二阶余项界。
    int side(int j,Box const& b,Seed z){
        prepare(j);
        bool in=true;
        int i=nodes[j/6].i;
        I d=(315*b.rad[3]+99)/100;
        I bound=i*i*(H+abs(b.mid[0])+b.rad[0])+acc[j]*(abs(b.mid[1])+b.rad[1]+abs(b.mid[2])+b.rad[2]);
        I remainder=I(W(bound)*d*d*U/(2*H*H))+2;
        for(int l=0;l<n;l++){
            auto& f=coeff[j*n+l];
            I a=f.ang+12*z.a;
            I y=cs(a,i)*(H-4-z.v)+cs(a+12,i)*z.v-ap*H;
            y+=f.c*b.mid[0]+f.x*b.mid[1]+f.y*b.mid[2];
            I g=i*(cs(a+3*n,i)*(H-4-z.v)+cs(a+12+3*n,i)*z.v);
            g+=f.c1*b.mid[0]+f.x1*b.mid[1]+f.y1*b.mid[2];
            I e1=abs(g)+abs(f.c1)*b.rad[0]+abs(f.x1)*b.rad[1]+abs(f.y1)*b.rad[2];
            I e=abs(f.c)*b.rad[0]+abs(f.x)*b.rad[1]+abs(f.y)*b.rad[2]+1024*H+remainder+I(W(e1)*d/H);
            if(y>e)return 0;
            if(y>=-e)in=false;
        }
        return in?1:2;
    }
    int local(int j,array<int,24>&a){
        int out=full;
        for(int k=0;k<12;k++)out&=Q[k][a[k]];
        if(!out)return 0;
        for(int k=0;k<6;k++){
            int x=a[12+k],y=a[18+k],p=type[slot(j,k)];
            bool zero=(x&1)&&(y&1);
            bool one=((x&1)&&(y&2))||((x&2)&&(y&1));
            int m=((p!=1&&zero)||(p!=0&&one))+2*(p!=0&&zero);
            out&=L[k][m];
            if(!out)break;
        }
        return out;
    }
    int infer(int j){
        int back=nodes[j].back;
        auto& a=masks[j];
        if(back<0)return local(j,a)?3:0;
        if(back<12){
            int z=local(j,a);
            return ((z&Q[back][1])?1:0)+((z&Q[back][2])?2:0);
        }
        a[back]=1;int u=local(j,a)?1:0;
        a[back]=2;if(local(j,a))u|=2;
        a[back]=3;return u;
    }
    bool propagate(int level,int& which){
        int lim=count[level-1];
        for(int j=lim-1;j>=0;j--){
            auto &t=nodes[j];
            for(int k=0;k<24;k++){
                int id=t.child[k];
                masks[j][k]=id&&id<lim?down[id]:3;
            }
            down[j]=infer(j);
            if(!down[j]){which=j;return false;}
        }
        return true;
    }
    void extract(int j,Proof& p){
        int must=down[j];
        auto &t=nodes[j];
        for(int k=0;k<24;k++){
            int a=masks[j][k];if(a==3)continue;
            masks[j][k]=3;
            if(infer(j)!=must){
                masks[j][k]=a;
                extract(t.child[k],p);
            }
        }
        for(int k=0;k<6;k++){
            int id=slot(j,k);int a=type[id];
            if(a==2)continue;
            type[id]=2;
            if(infer(j)!=must){
                type[id]=a;
                p.obs.emplace_back(id,a);
            }
        }
    }
    struct Point{I x,y;};
    vector<Point> xy;
    // 低精度的内部试探，只负责寻找可能矛盾的行。所有保留的符号均在下文独立复查。
    void propose(int level,Box const& b,Seed p){
        const I S=1LL<<26;
        const I M=H*256;
        const I scale=U/S;
        const int size=count[level-1];
        xy.resize(size);
        xy[0]={
            ((cs(12*p.a)*(H-4-p.v)+cs(12*(p.a+1))*p.v)/(U/256))-b.mid[0]*256,
            ((cs(12*p.a-3*n)*(H-4-p.v)+cs(12*(p.a+1)-3*n)*p.v)/(U/256))};
        I A=ap/scale;
        for(int j=0;j<size;j++){
            auto& z=nodes[j];
            if(j>0){
               I c=cs(z.X,-z.l)/scale,s=cs(z.X-3*n,-z.l)/scale;
               xy[j]=xy[z.parent];
               xy[j].x+=(z.sx*c*b.mid[1]-z.sy*s*b.mid[2])/(S/256);
               xy[j].y+=(z.sx*s*b.mid[1]+z.sy*c*b.mid[2])/(S/256);
            }
            for(int k=0;k<6;k++){
                int ang=2*n*k;I c=cs(ang,z.i)/scale,s=cs(ang-3*n,z.i)/scale;
                I x=(xy[j].x*c-xy[j].y*s)/S+b.mid[0]*256;
                I y=(xy[j].x*s+xy[j].y*c)/S;
                int state=1;
                if(abs(x)>M||abs(y)>M)state=0;
                else if(x*x+y*y>=(M/2)*(M/2)){
                    for(int u=0;u<n;u++)
                        if(x*(cs(12*u+6)/scale)+y*(cs(12*u+6-3*n)/scale)>A*M){state=0;break;}
                }
                type[slot(j,k)]=state;
            }
        }
    }
    bool possible(int level,Box const& b,Seed p,bool fast=true){
        const int size=count[level-1];
        if(fast)propose(level,b,p);
        else for(int j=0;j<6*size;j++)type[j]=side(j,b,p);
        int conflict;
        if(propagate(level,conflict))return true;
        Proof q{p,level,{}};
        extract(conflict,q);
        if(!covers(q,b))return true;
        fill(type.begin(),type.begin()+6*size,2);
        for(auto [r,t]:q.obs)type[r]=t;
        check(!propagate(level,conflict));
        certs++;
        recent.push_front(std::move(q));
        if(recent.size()>1800)recent.pop_back();
        return false;
    }
    bool covers(const Proof &q,const Box&b){
        check(last==b.mid[3]);
        for(auto [j,t]:q.obs){
            check(t==0||t==1);
            if(side(j,b,q.p)!=t)return false;
        }
        return true;
    }
    // 证书可以在邻近盒中重新使用，但每次都须重新核验所有内外观测。
    bool known(const Box&b){
        for(int j=0;j<int(recent.size());j++)if(covers(recent[j],b)){
            if(j>0)swap(recent[j],recent[0]);
            return true;
        }
        return false;
    }
    bool coarse(Box const& b,Seed p){
        // 先试根的 k=0。内点若来自任一反射份，来源的三个旋转像都必须允许。
        for(int id:{12,18}){
            int j=nodes[0].child[id];
            if(side(6*j,b,p)&&side(6*j+1,b,p)&&side(6*j+5,b,p))return true;
        }
        // 否则来自 Y，三种可能起点按 +/- 分别检验。
        for(int t:{0,6}){
            bool yes=false;
            for(int k:{0,1,5}){
                int j=nodes[0].child[t+k];
                if(side(6*j+k,b,p)&&side(mod(k+1,6),b,p)&&side(mod(k+5,6),b,p)&&side(k,b,p)){
                    yes=true;break;
                }
            }
            // 混合放置中间一份反向，不能在这里强制指定同一侧的中间出边。
            if(!yes){
                int j=nodes[0].child[6-t];
                if(!(side(6*j,b,p)&&side(1,b,p)&&side(5,b,p)))return false;
            }
        }
        return true;
    }
    void split(Box b,int depth){
        choose(b.mid[3]);
        int r=max_element(b.rad.begin(),b.rad.end())-b.rad.begin();
        if(b.rad[r]<4*b.rad[3])r=3;
        I w=b.rad[r];
        if(r==3)w*=4;
        if(w<3*H/2)for(int l=0;l<(n/2+1)*3;l++)if(!coarse(b,seeds[l])){
            leaves++;bydepth[0]++;return;
        }
        if(known(b)){leaves++;bydepth[recent[0].layer]++;return;}
        // 可以在小盒上寻找易用证书。想排除整个盒，仍需要 covers(...,b)。
        if(100*w<9*H){
            Box probe=b;
            if(depth<50)for(I& r:probe.rad)r/=8;
            if(!known(probe)){
                bool done=false;
                for(int d=2;d<=levels&&!done;d++){
                    if(1000*w>=(d==2?90:d==3?75:40)*H)continue;
                    int limit=depth<46?(n/2+1)*3:int(seeds.size());
                    for(int l=0;l<limit;l++){
                       Seed z=seeds[l];
                       if(!possible(d,probe,z,true)||(depth>=48&&l<(n/2+1)*3&&!possible(d,probe,z,false))){
                            if(covers(recent[0],b)){leaves++;bydepth[d]++;return;}
                            done=true;break;
                       }
                    }
                }
            }
        }
        if(depth>=maxdepth||b.rad[r]%2){
            leaves++;fail++;
            fprintf(stderr,"open at (%lld,%lld,%lld,%lld), maximum width %lld\n",
                    (long long)b.mid[0],(long long)b.mid[1],(long long)b.mid[2],
                    (long long)b.mid[3],(long long)w);
            throw logic_error("unresolved parameter box");
        }
        b.rad[r]/=2;
        b.mid[r]-=b.rad[r];split(b,depth+1);
        b.mid[r]+=2*b.rad[r];split(b,depth+1);
    }
    bool run(I piece=0){
        I q=I(1)<<a;
        split({{0,0,0,(2*piece+1)*H/(2*q)},{5*H/4,7*H/2,9*H/4,H/(2*q)}},a);
        printf("n=%d v=[%lld,%lld]/%lld  boxes=%lld  unresolved=%lld  proofs=%lld  excluded=",
               n,(long long)piece,(long long)piece+1,(long long)q,
               (long long)leaves,(long long)fail,(long long)certs);
        for(auto x:bydepth)printf(" %lld",(long long)x);
        puts("");fflush(stdout);
        return fail==0;
    }
};
int main(int argc,char** argv){
    int n=argc>=2?atoi(argv[1]):7;
    int a=argc>=3?atoi(argv[2]):4;
    check(n>=5&&n<=50&&a>=0&&a<=17);
    int low=argc>=4?atoi(argv[3]):0;
    int high=argc>=4?low+1:(1<<a);
    check(low>=0&&high<=(1<<a));
    for(int k=low;k<high;k++)if(!Verify(n,a).run(k))return 1;
    return 0;
}
