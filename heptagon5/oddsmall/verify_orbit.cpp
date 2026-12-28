// 正多边形五等分的 3+2 分组，整数区间排除程序。
// 连续角度 v 属于 [0,1]，转角为 pi*v/3。默认 n=7，分八个闭区间检查。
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
constexpr int levels = 5, maxdepth = 60;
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
    array<int,12> id{};
};
struct Edge{int row1=-1,row2=-1;};
struct Form{
    I x=0,y=0,c=0,x1=0,y1=0,c1=0;
    int ang=0;
};
struct Row{
    int id[4];
    int type; // 0 为外部，1 为内部，2 为未知，3 为出边方程。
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
    vector<Edge> edge;
    vector<Form> coeff;
    vector<Row> rows;
    vector<int> stack,reason;
    vector<unsigned char> used;
    deque<Proof> recent;
    int conflict=-1;
    I certs=0;
    vector<signed char> val;
    int count[levels],numvar[levels];
    I leaves=0,fail=0,bydepth[levels+1]={};


    I cs(int k,int i=0)const{
        check(i>=-levels&&i<=levels);
        return (*co)[(i+levels)*12*n+mod(k,12*n)];
    }
    int ang(int k)const{return mod(4*n*k,12*n);}
    // 表项 cs(k,i) 对应 cos(k*pi/(6*n)+i*theta)，theta 为当前角度盒的中点。
    void choose(I angle){
        if(last==angle)return;
        last=angle;
        auto& q=tables[angle];co=&q;
        if(!q.empty())return;
        q.reserve((2*levels+1)*12*n);
        for(int i=-levels;i<=levels;i++)for(int j=0;j<12*n;j++){
            I l=(j*H+I(i)*2*n*angle)%(12*n*H);
            if(l<0)l+=12*n*H;
            q.push_back(cosine(l,n*H));
        }
    }
    int slot(int i,int k)const{return 5*i+k;}
    int flip(int j)const{return (j+6)%12;}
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
            for(int k=0;k<12;k++)if(k!=t.back){
                int kind=k/3;
                Node h;
                h.order=t.order+1;h.parent=j;h.back=flip(k);
                h.i=t.i+((kind==0||kind==3)?1:-1);
                h.X=h.Y=-ang(k%3);h.l=kind<2?h.i:t.i;
                h.sx=kind<2?1:-1;
                h.sy=h.sx*((kind==0||kind==2)?1:-1);
                nodes.push_back(h);
            }
        }
        int N=nodes.size();
        edge.resize(N+1);
        for(int j=0;j<N;j++){
            Node &t=nodes[j];
            for(int k=0;k<12;k++){
                int id;
                if(k==t.back)id=nodes[t.parent].id[flip(k)];
                else{id=edge.size();edge.push_back({});}
                t.id[k]=id;
                int& w=k<6?edge[id].row1:edge[id].row2;
                check(w==-1);
                w=slot(j,k<6?3+k/3:k%3);
            }
            for(int k=0;k<3;k++){
                rows.push_back({{j+1,t.id[6+k],t.id[9+k],0},2});
                int a2=0;
                for(int q=j;q;q=nodes[q].parent){
                    int h=t.i-nodes[q].l;
                    a2+=h*h;
                }
                acc.push_back(a2);
                knownAngle.push_back(-1);
                coeff.resize(coeff.size()+n);
            }
            for(int k:{0,3})rows.push_back({{j+1,t.id[k],t.id[k+1],t.id[k+2]},3});
            numvar[t.order]=edge.size();
        }
        val.resize(edge.size());reason.resize(edge.size());used.resize(edge.size());
    }

    void prepare(int j){
        if(knownAngle[j]==last)return;
        knownAngle[j]=last;
        int h=j/3,k=j%3,i=nodes[h].i;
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
    // 第四坐标 a 属于 [0,1]，对应的角为 pi*a/3。使用 Taylor 二阶余项界。
    int side(int j,Box const& b,Seed z){
        prepare(j);
        bool in=true;
        int i=nodes[j/3].i;
        I d=(105*b.rad[3]+99)/100;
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
    bool force(int id,int v,int cause){
        if(val[id])return val[id]==v;
        reason[id]=cause;val[id]=v;stack.push_back(id);return true;
    }
    bool visit(int index,int end){
        if(index<0||index>=end)return true;
        conflict=index;auto &r=rows[index];int used=0,free=0,last=-1;
        int length=r.type==3?4:3;
        for(int j=0;j<length;j++){
            int v=val[r.id[j]];
            if(v==0)free++,last=j;
            else if(r.type==3&&j==0?v<0:v>0)used++;
        }
        int limit=r.type!=0;
        if(used>limit)return false;
        if(used==limit){
            for(int j=0;j<length;j++)if(!val[r.id[j]])
                if(!force(r.id[j],r.type==3&&j==0?1:-1,index))return false;
        }else if(r.type!=2){
            if(!free)return false;
            if(free==1&&!force(r.id[last],r.type==3&&last==0?-1:1,index))return false;
        }
        return true;
    }
    bool propagate(int level){
        const int size=count[level-1],end=5*size;
        fill(val.begin(),val.begin()+numvar[level-1],0);stack.clear();
        for(int index=0;index<end;index++){
            auto &r=rows[index];
            if(!r.type)for(int h=0;h<3;h++)check(force(r.id[h],-1,index));
        }
        for(int pos=0;pos<int(stack.size());pos++){
            int id=stack[pos];
            if(id<=int(nodes.size())){
                for(int j=0;j<5;j++)if(!visit(slot(id-1,j),end))return false;
            }else{
                if(!visit(edge[id].row1,end)||!visit(edge[id].row2,end))return false;
            }
        }
        return true;
    }
    void extract(int index,int target,Proof& p){
        auto &r=rows[index];
        int m=r.type==3?4:3;
        bool positive=false;
        for(int j=0;j<m;j++){
            int id=r.id[j];
            if(id!=target&&val[id]&&(r.type==3&&j==0?val[id]<0:val[id]>0))positive=true;
        }
        if(!r.type||(!positive&&r.type==1))p.obs.emplace_back(index,r.type);
        if(!r.type)return;
        for(int j=0;j<m;j++){
            int id=r.id[j];
            if(id==target||used[id]||!val[id])continue;
            bool lit=r.type==3&&j==0?val[id]<0:val[id]>0;
            if(positive&&!lit)continue;
            used[id]=1;
            extract(reason[id],id,p);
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
            for(int k=0;k<3;k++){
                int ang=4*n*k;I c=cs(ang,z.i)/scale,s=cs(ang-3*n,z.i)/scale;
                I x=(xy[j].x*c-xy[j].y*s)/S+b.mid[0]*256;
                I y=(xy[j].x*s+xy[j].y*c)/S;
                int state=1;
                if(abs(x)>M||abs(y)>M)state=0;
                else if(x*x+y*y>=(M/2)*(M/2)){
                    for(int u=0;u<n;u++)
                        if(x*(cs(12*u+6)/scale)+y*(cs(12*u+6-3*n)/scale)>A*M){state=0;break;}
                }
                rows[slot(j,k)].type=state;
            }
        }
    }
    bool possible(int level,Box const& b,Seed p,bool fast=true){
        const int size=count[level-1];
        if(fast)propose(level,b,p);
        else for(int i=0;i<size;i++)for(int j=0;j<3;j++)
            rows[slot(i,j)].type=side(3*i+j,b,p);
        if(propagate(level))return true;
        Proof q{p,level,{}};
        fill(used.begin(),used.begin()+numvar[level-1],0);
        extract(conflict,-1,q);
        sort(q.obs.begin(),q.obs.end());
        q.obs.erase(unique(q.obs.begin(),q.obs.end()),q.obs.end());
        if(!covers(q,b))return true;
        // 独立复核，仅保留证书中列出的观测，其余半平面信息全部丢弃。
        for(int i=0;i<size;i++)for(int j=0;j<3;j++)rows[slot(i,j)].type=2;
        for(auto [r,t]:q.obs)rows[r].type=t;
        check(!propagate(level));
        certs++;
        recent.push_front(std::move(q));
        if(recent.size()>1800)recent.pop_back();
        return false;
    }
    bool covers(const Proof &q,const Box&b){
        check(last==b.mid[3]);
        for(auto [j,t]:q.obs){
            check(j%5<3&&(t==0||t==1));
            if(side((j/5)*3+j%5,b,q.p)!=t)return false;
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
        for(int j=0;j<2;j++){
            bool ok=true;
            for(int k=0;k<3;k++)if(!side(3*(1+6+3*j)+k,b,p))ok=false;
            if(ok)return true;
        }
        for(int k=1;k<3;k++)if(!side(k,b,p))return false;
        for(int j=0;j<2;j++){
            bool ok=false;
            for(int k=0;k<3;k++)if(side(3*(1+3*j+k)+k,b,p))ok=true;
            if(!ok)return false;
        }
        return true;
    }
    void split(Box b,int depth){
        choose(b.mid[3]);
        int r=max_element(b.rad.begin(),b.rad.end())-b.rad.begin();
        if(b.rad[r]<2*b.rad[3])r=3;
        I w=b.rad[r];
        if(r==3)w*=2;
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
                for(int d=3;d<=levels&&!done;d++){
                    if(1000*w>=(d==3?90:d==4?70:30)*H)continue;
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
        split({{0,0,0,(2*piece+1)*H/(2*q)},{H,3*H,2*H,H/(2*q)}},a);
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
    int a=argc>=3?atoi(argv[2]):3;
    check(n>=5&&n<=50&&a>=0&&a<=17);
    int low=argc>=4?atoi(argv[3]):0;
    int high=argc>=4?low+1:(1<<a);
    check(low>=0&&high<=(1<<a));
    for(int k=low;k<high;k++)if(!Verify(n,a).run(k))return 1;
    return 0;
}
