// 正七边形五等分的等差角分组，整数区间排除程序。
// 连续角度 v 属于 [0,1]，转角为 pi*v。默认 n=7，分十六个闭区间检查。
// 编译要求支持 __int128 的 C++17 编译器。仅使用整数运算。
#include <algorithm>
#include <array>
#include <cstdint>
#include <numeric>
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
I mod(I j,I m){j%=m;return j<0?j+m:j;}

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
    vector<int> child;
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
    int n=7, h,step,beta,d,K;
    vector<I>* co=nullptr;
    unordered_map<I,vector<I>> tables;
    vector<I> knownAngle;
    vector<int> prepared;
    vector<int> acc;
    I last=-1,ap;
    vector<Seed> seeds;
    vector<Node> nodes;

    vector<Form> coeff;
    vector<int> type;
    vector<int> down;
    vector<vector<int>> masks;
    int Q[96][4]={};


    deque<Proof> recent;

    I certs=0;

    int count[levels];
    I leaves=0,fail=0,bydepth[levels+1]={};


    I cs(int k,int i=0)const{
        check(i>=-levels&&i<=levels);
        return (*co)[(i+levels)*K+mod(k,K)];
    }
    int ang(int k)const{return mod(K/h*k*step,K);}
    // 表项 cs(k,i) 对应 cos(k*pi/(K/2)+i*theta)，theta 为当前角度盒的中点。
    void choose(I angle){
        if(last==angle)return;
        last=angle;
        auto& q=tables[angle];co=&q;
        if(!q.empty())return;
        q.reserve((2*levels+1)*K);
        for(int i=-levels;i<=levels;i++)for(int j=0;j<K;j++){
            I l=(j*H+I(i)*K/2*angle)%(K*H);
            if(l<0)l+=K*H;
            q.push_back(cosine(l,d*n*H));
        }
    }
    int slot(int i,int k)const{return h*i+k;}
    int flip(int j)const{return (j+2*h)%(4*h);}
    Verify(int h,int step,int beta):h(h),step(step),beta(beta),d(h/gcd(h,12)),K(12*d*n){
        check((h==12||h==15||h==18)&&step>0&&2*step<h&&gcd(step,h)==1);
        check(beta==0||(beta==1&&h%6==0));
        choose(0);ap=cs(6*d);
        for(I v:{I(0),H/2-2,H/4-1})for(int j=0;j<=n/2;j++)seeds.push_back({j,v});
        for(int i:{1,3,5,6,7,9,11,13,15})for(int j=0;j<=n/2;j++)seeds.push_back({j,(H-4)*i/16});
        // 从同一张方程表展开有限树。除父子间的同一条边外不作任何顶点合并。
        nodes.push_back(Node{});
        for(int j=0;j<int(nodes.size());j++){
            Node t=nodes[j];count[t.order]=j+1;
            if(t.order+1==levels)continue;
            nodes[j].child.resize(4*h);
            for(int k=0;k<4*h;k++)if(k!=t.back){
                int kind=k/h;
                Node g;
                g.order=t.order+1;g.parent=j;g.back=flip(k);
                g.i=t.i+((kind==0||kind==3)?1:-1);
                g.X=g.Y=-ang(k%h);g.l=kind<2?g.i:t.i;
                g.sx=kind<2?1:-1;
                g.sy=g.sx*((kind==0||kind==2)?1:-1);
                nodes[j].child[k]=nodes.size();nodes.push_back(g);
            }
        }
        int N=nodes.size();
        type.resize(h*N,2);down.resize(N);masks.resize(count[levels-2],vector<int>(4*h,3));
        prepared.resize(h*N,-1);knownAngle.resize(h*N,-1);
        for(int j=0;j<N;j++){
            Node &t=nodes[j];int a2=0;
            for(int q=j;q;q=nodes[q].parent){
                int r=t.i-nodes[q].l;
                a2+=r*r;
            }
            acc.push_back(a2);
        }
        // v=q^+-q^- 非零时只有六种可能，由前两个差决定。
        int countP=0;
        for(int x=-1;x<=1;x++)for(int y=-1;y<=1;y++)if(x||y){
            vector<int> v={x,y};
            while(int(v.size())<h+2){
                int k=v.size();v.push_back((beta?1:-1)*v[k-1]-v[k-2]);
            }
            if(any_of(v.begin(),v.end(),[](int a){return abs(a)>1;}))continue;
            check(v[h]==x&&v[h+1]==y);
            int bit=1<<countP++;
            for(int k=0;k<h;k++){
                int a=int(v[mod(k-1,h)]>0)+int(v[k+1]>0)+int((beta?-1:1)*v[k]>0);
                int b=int(v[mod(k-1,h)]<0)+int(v[k+1]<0)+int((beta?-1:1)*v[k]<0);
                check(a==1&&b==1);
                for(int j=1;j<=3;j++){
                    if(j&(1<<(v[k]>0)))Q[k][j]|=bit;
                    if(j&(1<<(v[k]<0)))Q[h+k][j]|=bit;
                }
            }
        }
        check(countP==6);
    }

    void prepare(int j){
        if(knownAngle[j]==last)return;
        knownAngle[j]=last;
        int idx=j/h,k=j%h,i=nodes[idx].i;
        if(prepared[j]<0){prepared[j]=int(coeff.size());coeff.resize(coeff.size()+n);}
        for(int l=0;l<n;l++){
            int normal=(12*l+6)*d;
            int u=ang(k)-normal;
            Form f;f.c=cs(normal)-cs(u,i);f.c1=-i*cs(u+K/4,i);f.ang=u;
            for(int q=idx;q;q=nodes[q].parent){
                auto& r=nodes[q];int m=i-r.l;
                I c=cs(u+r.X,m),s=cs(u+r.Y+K/4,m);
                f.x+=r.sx*c;f.x1+=r.sx*m*s;
                f.y+=r.sy*s;f.y1-=r.sy*m*c;
            }
            coeff[prepared[j]+l]=f;
        }
    }
    // 第四坐标 a 属于 [0,1]，对应的角为 pi*a。使用 Taylor 二阶余项界。
    int side(int j,Box const& b,Seed z){
        prepare(j);
        bool in=true;
        int i=nodes[j/h].i;
        I err=(315*b.rad[3]+99)/100;
        I bound=i*i*(H+abs(b.mid[0])+b.rad[0])+acc[j/h]*(abs(b.mid[1])+b.rad[1]+abs(b.mid[2])+b.rad[2]);
        I remainder=I(W(bound)*err*err*U/(2*H*H))+2;
        for(int l=0;l<n;l++){
            auto& f=coeff[prepared[j]+l];
            I a=f.ang+12*d*z.a;
            I y=cs(a,i)*(H-4-z.v)+cs(a+12*d,i)*z.v-ap*H;
            y+=f.c*b.mid[0]+f.x*b.mid[1]+f.y*b.mid[2];
            I g=i*(cs(a+K/4,i)*(H-4-z.v)+cs(a+12*d+K/4,i)*z.v);
            g+=f.c1*b.mid[0]+f.x1*b.mid[1]+f.y1*b.mid[2];
            I e1=abs(g)+abs(f.c1)*b.rad[0]+abs(f.x1)*b.rad[1]+abs(f.y1)*b.rad[2];
            I e=abs(f.c)*b.rad[0]+abs(f.x)*b.rad[1]+abs(f.y)*b.rad[2]+1024*H+remainder+I(W(e1)*err/H);
            if(y>e)return 0;
            if(y>=-e)in=false;
        }
        return in?1:2;
    }
    bool local(int j,vector<int> const& a){
        int zz=1,zo=2,oz=4,spec=63;
        for(int k=0;k<h;k++){
            int x=a[2*h+k],y=a[3*h+k],p=type[slot(j,k)];
            bool zero=(x&1)&&(y&1);
            bool one=((x&1)&&(y&2))||((x&2)&&(y&1));
            bool L0=(p!=1&&zero)||(p!=0&&one);
            bool L1=p!=0&&zero;
            if(!L1)spec=0;
            else spec&=Q[k][a[k]]&Q[h+k][a[h+k]];
            int q=a[k]&a[k+h];
            int aa=(L0&&(q&1)?zz:0)|(L1&&(q&1)?oz:0);
            int bb=L1&&(q&1)?zz:0;
            int cc=L1&&(q&2)?zo:0;
            zz=aa;zo=bb;oz=cc;
            if(!(zz||zo||oz||spec))return false;
        }
        return (zz&1)||(zo&2)||(oz&4)||spec;
    }
    int infer(int j,bool leaf){
        int back=nodes[j].back;
        if(leaf){
            int k=back%h;
            if(!type[slot(j,k)])return 1;
            if(back<2*h&&(!type[slot(j,(k+h-1)%h)]||!type[slot(j,(k+1)%h)]))return 1;
            return 3;
        }
        auto &a=masks[j];
        if(back<0)return local(j,a)?3:0;
        a[back]=1;int allowed=local(j,a)?1:0;
        a[back]=2;if(local(j,a))allowed|=2;
        a[back]=3;return allowed;
    }
    bool propagate(int level,int& which){
        int lim=count[level-1];
        for(int j=lim-1;j>=0;j--){
            auto& t=nodes[j];bool leaf=t.order==level-1;
            if(!leaf)for(int k=0;k<4*h;k++){
                int id=t.child[k];
                masks[j][k]=id&&id<lim?down[id]:3;
            }
            down[j]=infer(j,leaf);
            if(!down[j]){which=j;return false;}
        }
        return true;
    }
    void extract(int j,Proof& p){
        int must=down[j];
        auto &t=nodes[j];bool leaf=t.order==p.layer-1;
        if(!leaf)for(int k=0;k<4*h;k++){
            int a=masks[j][k];if(a==3)continue;
            masks[j][k]=3;
            if(infer(j,false)!=must){
                masks[j][k]=a;
                extract(t.child[k],p);
            }
        }
        for(int k=0;k<h;k++){
            int id=slot(j,k);int a=type[id];
            if(a==2)continue;
            type[id]=2;
            if(infer(j,leaf)!=must){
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
            ((cs(12*d*p.a)*(H-4-p.v)+cs(12*d*(p.a+1))*p.v)/(U/256))-b.mid[0]*256,
            ((cs(12*d*p.a-K/4)*(H-4-p.v)+cs(12*d*(p.a+1)-K/4)*p.v)/(U/256))};
        I A=ap/scale;
        for(int j=0;j<size;j++){
            auto& z=nodes[j];
            if(j>0){
               I c=cs(z.X,-z.l)/scale,s=cs(z.X-K/4,-z.l)/scale;
               xy[j]=xy[z.parent];
               xy[j].x+=(z.sx*c*b.mid[1]-z.sy*s*b.mid[2])/(S/256);
               xy[j].y+=(z.sx*s*b.mid[1]+z.sy*c*b.mid[2])/(S/256);
            }
            for(int k=0;k<h;k++){
                int ang=K/h*k*step;I c=cs(ang,z.i)/scale,s=cs(ang-K/4,z.i)/scale;
                I x=(xy[j].x*c-xy[j].y*s)/S+b.mid[0]*256;
                I y=(xy[j].x*s+xy[j].y*c)/S;
                int state=1;
                if(abs(x)>M||abs(y)>M)state=0;
                else if(x*x+y*y>=(M/2)*(M/2)){
                    for(int u=0;u<n;u++)
                        if(x*(cs((12*u+6)*d)/scale)+y*(cs((12*u+6)*d-K/4)/scale)>A*M){state=0;break;}
                }
                type[slot(j,k)]=state;
            }
        }
    }
    bool possible(int level,Box const& b,Seed p,bool fast=true){
        const int size=count[level-1];
        if(fast)propose(level,b,p);
        else for(int j=0;j<h*size;j++)type[j]=side(j,b,p);
        int conflict;
        if(propagate(level,conflict))return true;
        Proof q{p,level,{}};
        extract(conflict,q);
        if(!covers(q,b))return true;
        fill(type.begin(),type.begin()+h*size,2);
        for(auto [r,t]:q.obs)type[r]=t;
        check(!propagate(level,conflict));
        certs++;
        recent.push_front(std::move(q));
        if(recent.size()>96)recent.pop_back();
        return false;
    }
    bool covers(Proof &q,const Box&b){
        check(last==b.mid[3]);
        for(int i=0;i<int(q.obs.size());i++){
            auto [j,t]=q.obs[i];check(t==0||t==1);
            if(side(j,b,q.p)!=t){if(i)swap(q.obs[0],q.obs[i]);return false;}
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
    int child(int j,int e)const{
        if(nodes[j].back==e)return nodes[j].parent;
        check(nodes[j].child[e]>0);return nodes[j].child[e];
    }
    bool support(int j,int k,int sg,Box const& b,Seed p){
        if(!side(slot(j,k),b,p)||!side(slot(j,(k+h-1)%h),b,p)||!side(slot(j,(k+1)%h),b,p))return false;
        if(!side(slot(child(j,k+sg*h),k),b,p))return false;
        if(side(slot(child(j,k+(1-sg)*h),k),b,p))return true;
        int spec=Q[k+sg*h][2];
        for(int l=0;l<h;l++){
            if(!side(slot(j,l),b,p))return false;
            for(int t=0;t<2;t++)if(spec&Q[l+t*h][2])
               if(!side(slot(child(j,l+t*h),l),b,p))spec&=Q[l+t*h][1];
            if(!spec)return false;
        }
        return true;
    }
    bool coarse(Box const& b,Seed p){
        for(int t:{0,1})if(support(nodes[0].child[(2+t)*h],0,t,b,p))return true;
        for(int t:{0,1}){
            if(!support(0,1,t,b,p)&&!support(0,h-1,t,b,p)&&!support(0,0,t^beta,b,p))return false;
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
                    if(1000*w>=(d==2?90:d==3?75:2)*H)continue;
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
        I q=16;
        split({{0,0,0,(2*piece+1)*H/(2*q)},{H,4*H,3*H,H/(2*q)}},4);
        printf("h=%d beta=%d step=%d n=%d v=[%lld,%lld]/%lld  boxes=%lld  unresolved=%lld  proofs=%lld  excluded=",
               h,beta,step,n,(long long)piece,(long long)piece+1,(long long)q,
               (long long)leaves,(long long)fail,(long long)certs);
        for(auto x:bydepth)printf(" %lld",(long long)x);
        puts("");fflush(stdout);
        return fail==0;
    }
};
int main(int argc,char**argv){
    if(argc==1){
        for(int h:{12,15,18})for(int step=1;2*step<h;step++){
            if(gcd(step,h)!=1)continue;
            for(int beta=0;beta<=(h%2==0);beta++)
                for(int k=0;k<16;k++)if(!Verify(h,step,beta).run(k))return 1;
        }
        return 0;
    }
    check(argc>=4&&argc<=6);
    int h=atoi(argv[1]),step=atoi(argv[2]),beta=atoi(argv[3]);
    int lo=argc>=5?atoi(argv[4]):0;
    int hi=argc>=6?atoi(argv[5]):16;
    check(0<=lo&&lo<hi&&hi<=16);
    for(int k=lo;k<hi;k++)if(!Verify(h,step,beta).run(k))return 1;
}
