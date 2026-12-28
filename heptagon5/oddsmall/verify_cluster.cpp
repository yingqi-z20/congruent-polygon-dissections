// 正多边形五等分的 3+2 分组，整数区间排除程序。
// 参数可选 n a，转角为 2*pi*a/n。无参数时检查 n=7 的 a=1,2,3。
// 编译要求支持 __int128 的 C++17 编译器。仅使用整数运算。
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <stdexcept>
#include <vector>
using namespace std;
using I = int64_t;
using W = __int128_t;
constexpr I U = I(1)<<30, H = I(1)<<20;
constexpr int levels = 5, maxdepth = 48;
void check(bool f){ if(!f) throw logic_error("internal limit or consistency check"); }
int mod(int j,int m){j%=m;return j<0?j+m:j;}

// 误差 <2/U，见说明文档。角为 j*pi/(6*n)。
I cosine(int j,int n){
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

struct Box{ array<I,3> mid,rad; };
struct Seed{ int a; I v; }; // p=(H-4-v)/H * v_a + v/H * v_(a+1)
struct Node{
    int i=0,order=0,parent=-1,back=-1,X=0,Y=0,sx=0,sy=0;
    array<int,12> id{};
};
struct Edge{int row1=-1,row2=-1;};
struct Form{
    I x,y,c,apothem;
    int ang;
};
struct Row{
    int id[4];
    int type; // 0 为外部，1 为内部，2 为未知，3 为出边方程。
};

struct Verify{
    int n,a;
    vector<I> co;
    vector<Seed> seeds;
    vector<Node> nodes;
    vector<Edge> edge;
    vector<Form> coeff;
    vector<Row> rows;
    vector<int> stack;
    vector<signed char> val;
    int count[levels],numvar[levels];
    I leaves=0,fail=0,bydepth[levels+1]={};

    I cs(int k)const{return co[mod(k,12*n)];}
    int ang(int i,int k)const{return mod(12*a*i+4*n*k,12*n);}
    int slot(int i,int k)const{return 5*i+k;}
    int flip(int j)const{return (j+6)%12;}
    Verify(int n,int a):n(n),a(a){
        check(n>=5&&n<=50&&a>=0&&a<n);
        for(int j=0;j<12*n;j++)co.push_back(cosine(j,n));
        for(I v:{I(0),H/2-2,H/4-1})for(int j=0;j<=n/2;j++)seeds.push_back({j,v});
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
                h.X=h.Y=-ang(kind<2?h.i:t.i,k%3);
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
                for(int l=0;l<n;l++){
                    int normal=12*l+6;
                    int u=ang(t.i,k)-normal;
                    Form f{0,0,cs(normal)-cs(u),cs(6),u};
                    for(int q=j;q;q=nodes[q].parent){
                        auto& r=nodes[q];
                        f.x+=r.sx*cs(u+r.X);
                        f.y+=r.sy*cs(u+r.Y+3*n);
                    }
                    coeff.push_back(f);
                }
            }
            for(int k:{0,3})rows.push_back({{j+1,t.id[k],t.id[k+1],t.id[k+2]},3});
            numvar[t.order]=edge.size();
        }
        val.resize(edge.size());
    }

    // 判断第 j 个点是否对整个参数盒严格在母图内、严格在外、或待定。
    int side(int j,Box const& b,Seed z)const{
        bool in=true;
        for(int l=0;l<n;l++){
            auto& f=coeff[j*n+l];
            I y=cs(f.ang+12*z.a)*(H-4-z.v)+cs(f.ang+12*(z.a+1))*z.v-f.apothem*H;
            y+=f.c*b.mid[0]+f.x*b.mid[1]+f.y*b.mid[2];
            I e=abs(f.c)*b.rad[0]+abs(f.x)*b.rad[1]+abs(f.y)*b.rad[2]+256*H;
            if(y>e)return 0;
            if(y>=-e)in=false;
        }
        return in?1:2;
    }

    bool force(int id,int v){
        if(val[id])return val[id]==v;
        val[id]=v;stack.push_back(id);return true;
    }
    bool visit(int index,int end){
        if(index<0||index>=end)return true;
        auto &r=rows[index];int used=0,free=0,last=-1;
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
                if(!force(r.id[j],r.type==3&&j==0?1:-1))return false;
        }else if(r.type!=2){
            if(!free)return false;
            if(free==1&&!force(r.id[last],r.type==3&&last==0?-1:1))return false;
        }
        return true;
    }
    bool possible(int level,Box const& b,Seed p){
        const int size=count[level-1],end=5*size;
        fill(val.begin(),val.begin()+numvar[level-1],0);stack.clear();
        for(int i=0;i<size;i++)for(int j=0;j<3;j++){
            auto &r=rows[slot(i,j)];
            r.type=side(3*i+j,b,p);
            if(!r.type)for(int h=0;h<3;h++)if(!force(r.id[h],-1))return false;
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
        int r=max_element(b.rad.begin(),b.rad.end())-b.rad.begin();
        I w=b.rad[r];
        if(w<3*H/2)for(Seed z:seeds)if(!coarse(b,z)){
            leaves++;bydepth[0]++;return;
        }
        for(int d=2;d<=levels;d++){
            if(1000*w>=(d==2?140:d==3?70:d==4?22:7)*H)continue;
            for(Seed z:seeds)if(!possible(d,b,z)){
                leaves++;bydepth[d]++;return;
            }
        }
        if(depth>=maxdepth||w%2){leaves++;fail++;return;}
        b.rad[r]/=2;
        b.mid[r]-=b.rad[r];split(b,depth+1);
        b.mid[r]+=2*b.rad[r];split(b,depth+1);
    }
    bool run(){
        split({{0,0,0},{H,3*H,2*H}},0);
        printf("n=%d a=%d  boxes=%lld  unresolved=%lld  excluded=",n,a,(long long)leaves,(long long)fail);
        for(auto x:bydepth)printf(" %lld",(long long)x);
        puts("");fflush(stdout);return fail==0;
    }
};
int main(int argc,char** argv){
    if(argc==3)return Verify(atoi(argv[1]),atoi(argv[2])).run()?0:1;
    if(argc!=1)return 2;
    for(int a=1;a<=3;a++)if(!Verify(7,a).run())return 1;
    return 0;
}
