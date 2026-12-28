// 正七边形五等分的六次单位根分组，允许实轴位移，整数区间排除程序。
// 连续角度 v 属于 [0,1]，转角为 pi*v。每种取向默认分六十四个闭区间检查。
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
constexpr int maxdepth = 88;
struct Unresolved{};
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

struct Box{ array<I,5> mid,rad; };
struct Seed{ int a; I v; I len=H-4; }; // p=(len-v)/H * v_a + v/H * v_(a+1)
struct Node{
    int i=0,order=0,parent=-1,back=-1,X=0,Y=0,sx=0,sy=0,l=0,sg=0;
    array<int,15> child{};
};
struct Form{
    I x=0,y=0,c=0,x1=0,y1=0,c1=0,r=0,r1=0;
    int ang=0;
};
// 五个坐标归一为 [-1,1] 以后，一个半平面条件的仿射下界。
struct Lower{
    I mid;
    array<I,5> span;
    bool incompatible(Lower const& q)const{
        auto ok=[&](I a,I b){
            W z=W(a)*mid + W(b)*q.mid;
            if(z<=0)return false;
            for(int i=0;i<5;i++){
                W s=W(a)*span[i]+W(b)*q.span[i];
                z-=s<0?-s:s;if(z<=0)return false;
            }
            return true;
        };
        if(mid<=0&&q.mid<=0)return false;
        for(int i=0;i<5;i++)if((span[i]<0)!=(q.span[i]<0))
            if(ok(abs(q.span[i]),abs(span[i])))return true;
        return false;
    }
};
struct Few{
    int cnt=0;
    Lower data[4];
    bool impossible(Few const&q)const{
        for(int i=0;i<cnt;i++)for(int j=0;j<q.cnt;j++)
            if(!data[i].incompatible(q.data[j]))return false;
        return true;
    }
};
struct Plane{
    I z,c,x,y,r, z1,c1,x1,y1,r1;
    int i, acc;
    Lower boundLow(Box const& b,I ang,I d)const{
        I g=z+c*b.mid[0]+x*b.mid[1]+y*b.mid[2]+r*b.mid[4];
        I bound=i*i*(H+abs(b.mid[0])+b.rad[0])+acc*(abs(b.mid[0])+b.rad[0]+abs(b.mid[1])+b.rad[1]+abs(b.mid[2])+b.rad[2]+abs(b.mid[4])+b.rad[4]);
        I remainder=I(W(bound)*d*d*U/(2*H*H))+2;
        I column=abs(c1)*b.rad[0]+abs(x1)*b.rad[1]+abs(y1)*b.rad[2]+abs(r1)*b.rad[4];
        I slope=I(W(z1+c1*b.mid[0]+x1*b.mid[1]+y1*b.mid[2]+r1*b.mid[4])*3141592653589793LL/(W(1000000000000000LL)*H));
        g+=slope*(b.mid[3]-ang)-2048*H-remainder-I(W(column)*d/H);
        return {g,{c*b.rad[0],x*b.rad[1],y*b.rad[2],slope*b.rad[3],r*b.rad[4]}};
    }
    bool covers(Box const& b,I d)const{
        I g=z+c*b.mid[0]+x*b.mid[1]+y*b.mid[2]+r*b.mid[4];
        if(g<=0)return false;
        I base=abs(c)*b.rad[0]+abs(x)*b.rad[1]+abs(y)*b.rad[2]+abs(r)*b.rad[4]+1024*H;
        if(g<=base)return false;
        I bound=i*i*(H+abs(b.mid[0])+b.rad[0])+acc*(abs(b.mid[0])+b.rad[0]+abs(b.mid[1])+b.rad[1]+abs(b.mid[2])+b.rad[2]+abs(b.mid[4])+b.rad[4]);
        I remainder=I(W(bound)*d*d*U/(2*H*H))+2;
        I deriv=abs(z1+c1*b.mid[0]+x1*b.mid[1]+y1*b.mid[2]+r1*b.mid[4])+abs(c1)*b.rad[0]+abs(x1)*b.rad[1]+abs(y1)*b.rad[2]+abs(r1)*b.rad[4];
        return g>base+remainder+I(W(deriv)*d/H);
    }
};
// 一组严格的外侧观测，足以在一颗有限树中排除粗略的覆盖条件。
struct Coarse{
    vector<Plane> planes;
    I ang=0;
    bool residual(Box const& b,Few& f){
        I shift=abs(b.mid[3]-ang)+b.rad[3];if(shift>H/16)return false;
        I d=(315*shift+99)/100;
        f.cnt=0;
        for(int j=0;j<int(planes.size());j++){
            auto lo=planes[j].boundLow(b,ang,d);
            I r=0;for(I z:lo.span)r+=abs(z);
            if(lo.mid>r)continue;
            if(lo.mid<=-r||f.cnt==4){if(j)swap(planes[j],planes[0]);return false;}
            bool same=false;
            for(int k=0;k<f.cnt;k++)if(f.data[k].span==lo.span){
                f.data[k].mid=min(f.data[k].mid,lo.mid);same=true;break;
            }
            if(!same)f.data[f.cnt++]=lo;
        }
        return true;
    }
    bool covers(Box const& b){
        I shift=abs(b.mid[3]-ang)+b.rad[3];if(shift>H/16)return false;
        I d=(315*shift+99)/100;
        for(int j=0;j<int(planes.size());j++)if(!planes[j].covers(b,d)){
            if(j)swap(planes[j],planes[0]);
            return false;
        }
        return true;
    }
};
struct Proof{
    Seed p;
    int layer;
    vector<pair<int,int>> obs;
};
template<int levels> struct Verify{
    int n;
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
    vector<array<int,15>> masks;
    int Q[6][4]={},Y[3][4]={},T[3][64]={},mirror[64]={};
    int beta;


    deque<Proof> recent;
    deque<Coarse> near;
    Coarse pres;
    bool record=false;
    // 允许两组这类观测合用。检查同一盒内两组同时失效的可能性。
    bool divide(Box const& b){
        Few cand[6];int m=0;
        for(int j=0;j<min(12,int(near.size()));j++)if(near[j].residual(b,cand[m])){
            if(cand[m].cnt==0)return true;
            for(int k=0;k<m;k++)if(cand[m].impossible(cand[k]))return true;
            m++;if(m==6)break;
        }
        return false;
    }
    bool nearby(Box const& b){
        for(int j=0;j<int(near.size());j++)if(near[j].covers(b)){
            if(j)swap(near[j],near[0]);return true;
        }
        return false;
    }
    bool geometric(Box const& b){
        record=true;pres.ang=b.mid[3];
        for(int l=0;l<12;l++){
            pres.planes.clear();
            if(!coarse(b,seeds[l])){
                record=false;
                check(!pres.planes.empty()&&pres.covers(b));
                near.push_front(std::move(pres));
                if(near.size()>48)near.pop_back();
                return true;
            }
        }
        record=false;
        return false;
    }

    I certs=0;

    int count[levels];
    I leaves=0,fail=0,bydepth[levels+1]={},dual=0;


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
            I l=(j*H+I(i)*6*n*angle)%(12*n*H);
            if(l<0)l+=12*n*H;
            q.push_back(cosine(l,n*H));
        }
    }
    int slot(int i,int k)const{return 3*i+k;}
    int flip(int j)const{return j<12?(j+6)%12:j;}
    Verify(int n,int beta):n(n),beta(beta){
        check(n==7&&(beta==0||beta==1));
        choose(0);ap=cs(6);
        for(I v:{I(0),H/2-2,H/4-1})for(int j=0;j<=n/2;j++)seeds.push_back({j,v});
        for(int i:{1,3,5,6,7,9,11,13,15})for(int j=0;j<=n/2;j++)seeds.push_back({j,(H-4)*i/16});
        for(int i=1;i<32;i+=2)for(int j=0;j<=n/2;j++)seeds.push_back({j,(H-4)*i/32});
        for(int i=1;i<64;i+=2)for(int j=0;j<=n/2;j++)seeds.push_back({j,(H-4)*i/64});
        for(I len:{H/2,3*H/4,7*H/8,15*H/16,H-H/64,H-H/256})for(int i=0;i<8;i++)for(int j=0;j<=n/2;j++)seeds.push_back({j,len*i/8,len});
        // 从同一张方程表展开有限树。除父子间的同一条边外不作任何顶点合并。
        nodes.push_back(Node{});
        for(int j=0;j<int(nodes.size());j++){
            Node t=nodes[j];count[t.order]=j+1;
            if(t.order+1==levels)continue;
            for(int k=0;k<15;k++)if(k!=t.back){
                int kind=k/3;
                Node h;
                h.order=t.order+1;h.parent=j;h.back=flip(k);
                h.i=t.i+(kind>=4?0:(kind==0||kind==3)?1:-1);
                h.sg=kind==4?6*n-t.sg:t.sg;
                h.X=h.Y=-ang(k%3)-h.sg;h.l=kind<2?h.i:t.i;
                h.sx=kind==4||kind<2?1:-1;
                h.sy=h.sx*((kind==0||kind==2)?1:-1);
                nodes[j].child[k]=nodes.size();nodes.push_back(h);
            }
        }
        int N=nodes.size();
        type.resize(3*N,2);down.resize(N);masks.resize(N);
        for(int j=0;j<N;j++){
            Node &t=nodes[j];
            for(int k=0;k<3;k++){
                int a2=0;
                for(int q=j;q;q=nodes[q].parent){
                    int h=t.i-nodes[q].l;
                    int h2=nodes[q].back>=12?0:h+nodes[q].sx*nodes[q].sy;
                    a2+=h*h+h2*h2;
                }
                acc.push_back(a2);
                knownAngle.push_back(-1);
                coeff.resize(coeff.size()+n);
            }
        }
        int count=0;
        int states[4][4]={};
        states[0][0]=1;states[0][3]=2;states[3][0]=4;states[3][3]=8;
        states[1][1]=16;states[2][2]=32;
        for(int i=0;i<64;i++){
            mirror[i]=(i&9)|((i&2)<<1)|((i&4)>>1)|(beta?((i&16)<<1)|((i&32)>>1):(i&48));
            check(mirror[mirror[i]]==i||mirror[i]>i);
        }
        for(int i=-1;i<3;i++)for(int j=-1;j<3;j++)for(int bits=0;bits<8;bits++){
            if((i<0)!=(j<0))continue;
            int t[3]={};bool ok=true;
            for(int k=0;k<3;k++){
                int target=(bits>>k)&1;
                int a=target-int(i>=0&&i!=k);
                int b=target-int(j>=0&&j!=k);
                if(a<0||b<0){ok=false;break;}
                t[k]=states[(i==k)+2*(j==k)][a+2*b];
                check(t[k]);
            }
            if(!ok)continue;
            int bit=1<<count++;check(count<=20);
            for(int k=0;k<3;k++){
                for(int u=0;u<4;u++){
                    if(u&(1<<(i==k)))Q[k][u]|=bit;
                    if(u&(1<<(j==k)))Q[k+3][u]|=bit;
                    if(u&(1<<((bits>>k)&1)))Y[k][u]|=bit;
                }
                for(int u=0;u<64;u++)if(u&t[k])T[k][u]|=bit;
            }
        }
        check(count==20);
    }
    void prepare(int j){
        if(knownAngle[j]==last)return;
        knownAngle[j]=last;
        int h=j/3,k=j%3,i=nodes[h].i;
        for(int l=0;l<n;l++){
            int normal=12*l+6;
            int u=ang(k)+nodes[h].sg-normal;
            Form f;f.c=cs(normal)-cs(u,i);f.c1=-i*cs(u+3*n,i);f.ang=u;
            for(int q=h;q;q=nodes[q].parent){
                auto& r=nodes[q];int m=i-r.l;
                I c=cs(u+r.X,m),s=cs(u+r.Y+3*n,m);
                if(r.back>=12){f.r+=r.sx*c;f.r1+=r.sx*m*s;continue;}
                f.c-=r.sx*c;f.c1-=r.sx*m*s;
                m+=r.sy*r.sx;
                c=cs(u+r.X,m);s=cs(u+r.Y+3*n,m);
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
        int i=nodes[j/3].i;
        I d=(315*b.rad[3]+99)/100;
        I bound=i*i*(H+abs(b.mid[0])+b.rad[0])+acc[j]*(abs(b.mid[0])+b.rad[0]+abs(b.mid[1])+b.rad[1]+abs(b.mid[2])+b.rad[2]+abs(b.mid[4])+b.rad[4]);
        I remainder=I(W(bound)*d*d*U/(2*H*H))+2;
        for(int l=0;l<n;l++){
            auto& f=coeff[j*n+l];
            I a=f.ang+12*z.a;
            I y=cs(a,i)*(z.len-z.v)+cs(a+12,i)*z.v-ap*H;
            I rt=f.r;
            y+=f.c*b.mid[0]+f.x*b.mid[1]+f.y*b.mid[2]+rt*b.mid[4];
            I g=i*(cs(a+3*n,i)*(z.len-z.v)+cs(a+12+3*n,i)*z.v);
            g+=f.c1*b.mid[0]+f.x1*b.mid[1]+f.y1*b.mid[2]+f.r1*b.mid[4];
            I e1=abs(g)+abs(f.c1)*b.rad[0]+abs(f.x1)*b.rad[1]+abs(f.y1)*b.rad[2]+abs(f.r1)*b.rad[4];
            I e=abs(f.c)*b.rad[0]+abs(f.x)*b.rad[1]+abs(f.y)*b.rad[2]+abs(rt)*b.rad[4]+1024*H+remainder+I(W(e1)*d/H);
            if(y>e){
                if(record)pres.planes.push_back({cs(a,i)*(z.len-z.v)+cs(a+12,i)*z.v-ap*H,f.c,f.x,f.y,f.r,
                            i*(cs(a+3*n,i)*(z.len-z.v)+cs(a+12+3*n,i)*z.v),f.c1,f.x1,f.y1,f.r1,i,acc[j]});
                return 0;
            }
            if(y>=-e)in=false;
        }
        return in?1:2;
    }
    bool centerAllowed(int node,int l,Box const& b,Seed z){
        // 对每个 k 和每个符号，c ± w^k(Z+w^-l e)-w^a e 都应落在 P 中。
        for(int k=0;k<3;k++){
            int j=slot(node,k);prepare(j);
            int i=nodes[node].i;
            I d=(315*b.rad[3]+99)/100;
            I bound=i*i*(H+abs(b.mid[0])+b.rad[0])+acc[j]*(abs(b.mid[0])+b.rad[0]+abs(b.mid[1])+b.rad[1]+abs(b.mid[2])+b.rad[2]+abs(b.mid[4])+b.rad[4]);
            I remainder=I(W(bound)*d*d*U/(2*H*H))+2;
            for(int o=0;o<n;o++){
                auto& f=coeff[j*n+o];
                I a=f.ang+12*z.a;
                I ns=cs(12*o+6);
                I right=(b.mid[4]>0?min({ns,cs(12*o+6+4*n),cs(12*o+6-4*n)}):max({ns,cs(12*o+6+4*n),cs(12*o+6-4*n)}));
                I shift=cs(12*o+6-ang(k-l));
                I y=cs(a,i)*(z.len-z.v)+cs(a+12,i)*z.v;
                y+=(f.c-ns)*b.mid[0]+f.x*b.mid[1]+f.y*b.mid[2]+(f.r+shift)*b.mid[4];
                I g=i*(cs(a+3*n,i)*(z.len-z.v)+cs(a+12+3*n,i)*z.v);
                g+=f.c1*b.mid[0]+f.x1*b.mid[1]+f.y1*b.mid[2]+f.r1*b.mid[4];
                I e1=abs(g)+abs(f.c1)*b.rad[0]+abs(f.x1)*b.rad[1]+abs(f.y1)*b.rad[2]+abs(f.r1)*b.rad[4];
                I e=abs(f.x)*b.rad[1]+abs(f.y)*b.rad[2]+1024*H+remainder+I(W(e1)*d/H);
                I base=ns*b.mid[0]-right*b.mid[4]-ap*H;
                for(I s:{I(1),I(-1)}){
                    I c0=ns+s*(f.c-ns), r0=s*(f.r+shift)-right;
                    if(base+s*y>e+abs(c0)*b.rad[0]+abs(r0)*b.rad[4]){
                        if(record)pres.planes.push_back({s*(cs(a,i)*(z.len-z.v)+cs(a+12,i)*z.v)-ap*H,c0,s*f.x,s*f.y,r0,
                            s*i*(cs(a+3*n,i)*(z.len-z.v)+cs(a+12+3*n,i)*z.v),s*f.c1,s*f.x1,s*f.y1,s*f.r1,i,acc[j]});
                        return false;
                    }
                }
            }
        }
        return true;
    }
    int full(int k)const{return k>=12?63:3;}
    int local(int j){
        auto &a=masks[j];
        int z=(1<<20)-1;
        for(int k=0;k<6;k++)z&=Q[k][a[k]];
        for(int k=0;k<3;k++){
            int x=a[6+k],y=a[9+k],p=type[slot(j,k)];
            int zero=x&y&1,one=((x&1)&&(y&2))||((x&2)&&(y&1));
            int m=((p!=1&&zero)||(p!=0&&one))+2*(p!=0&&zero);
            z&=Y[k][m]&T[k][a[12+k]];
        }
        return z;
    }
    int infer(int j){
        int back=nodes[j].back,z=local(j);
        if(!z||back<0)return z?3:0;
        if(back<6)return int(bool(z&Q[back][1]))+2*int(bool(z&Q[back][2]));
        if(back>=12){
            int v=0;
            for(int q=1;q<=32;q*=2)if(z&T[back-12][q])v|=q;
            return mirror[v];
        }
        auto &a=masks[j];
        a[back]=1;int v=local(j)?1:0;
        a[back]=2;if(local(j))v|=2;
        a[back]=3;return v;
    }
    int small[15][8]={};
    void fillSmall(){
        for(int k=0;k<15;k++){
            nodes[0].back=k;
            for(int i=0;i<15;i++)masks[0][i]=full(i);
            for(int bits=0;bits<8;bits++){
                for(int i=0;i<3;i++)type[i]=(bits>>i)&1;
                small[k][bits]=infer(0);
            }
        }
        nodes[0].back=-1;
    }

    bool propagate(int level,int& which,bool simple=false){
        int lim=count[level-1];
        for(int j=lim-1;j>=0;j--){
            auto &t=nodes[j];
            if(simple&&t.order==level-1){
                int bits=0;for(int h=0;h<3;h++)bits+=type[3*j+h]<<h;
                down[j]=small[t.back][bits];
                if(!down[j]){which=j;return false;}
                continue;
            }
            for(int k=0;k<15;k++){
                int id=t.child[k];
                masks[j][k]=id&&id<lim?down[id]:full(k);
            }
            down[j]=infer(j);
            if(!down[j]){which=j;return false;}
        }
        return true;
    }
    void extract(int j,Proof& p){
        if(nodes[j].order==p.layer-1)for(int k=0;k<15;k++)masks[j][k]=full(k);
        int must=down[j];
        auto &t=nodes[j];
        for(int k=0;k<15;k++){
            int a=masks[j][k];if(a==full(k))continue;
            masks[j][k]=full(k);
            if(infer(j)!=must){
                masks[j][k]=a;
                extract(t.child[k],p);
            }
        }
        for(int k=0;k<3;k++){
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
            ((cs(12*p.a)*(p.len-p.v)+cs(12*(p.a+1))*p.v)/(U/256))-b.mid[0]*256,
            ((cs(12*p.a-3*n)*(p.len-p.v)+cs(12*(p.a+1)-3*n)*p.v)/(U/256))};
        I A=ap/scale;
        for(int j=0;j<size;j++){
            auto& z=nodes[j];
            if(j>0){
               I c=cs(z.X,-z.l)/scale,s=cs(z.X-3*n,-z.l)/scale;
               xy[j]=xy[z.parent];
               if(z.back>=12){
                   xy[j].x+=(z.sx*c*b.mid[4])/(S/256);
                   xy[j].y+=(z.sx*s*b.mid[4])/(S/256);
               }else{
               int l=-z.l+z.sx*z.sy;
               I a=cs(z.X,l)/scale,b2=cs(z.X-3*n,l)/scale;
               xy[j].x+=(z.sx*a*b.mid[1]-z.sy*b2*b.mid[2]-z.sx*c*b.mid[0])/(S/256);
               xy[j].y+=(z.sx*b2*b.mid[1]+z.sy*a*b.mid[2]-z.sx*s*b.mid[0])/(S/256);
               }
            }
            for(int k=0;k<3;k++){
                int ang=4*n*k+z.sg;I c=cs(ang,z.i)/scale,s=cs(ang-3*n,z.i)/scale;
                I x=(xy[j].x*c-xy[j].y*s)/S+b.mid[0]*256;
                I y=(xy[j].x*s+xy[j].y*c)/S;
                int state=1;
                if(abs(x)>M||abs(y)>M)state=0;
                else if(x*x+y*y>=(M/2)*(M/2)){
                    I Y=abs(y);
                    if(-x*S>A*M||x*(cs(6)/scale)+Y*(cs(6-3*n)/scale)>A*M
                       ||x*(cs(18)/scale)+Y*(cs(18-3*n)/scale)>A*M
                       ||x*(cs(30)/scale)+Y*(cs(30-3*n)/scale)>A*M)state=0;
                }
                type[slot(j,k)]=state;
            }
        }
    }
    bool possible(int level,Box const& b,Seed p,bool fast=true){
        const int size=count[level-1];
        if(fast)propose(level,b,p);
        else for(int j=0;j<3*size;j++)type[j]=side(j,b,p);
        int conflict;
        if(propagate(level,conflict,fast))return true;
        Proof q{p,level,{}};
        extract(conflict,q);
        if(!covers(q,b))return true;
        fill(type.begin(),type.begin()+3*size,2);
        for(auto [r,t]:q.obs)type[r]=t;
        check(!propagate(level,conflict));
        certs++;
        recent.push_front(std::move(q));
        if(recent.size()>64)recent.pop_back();
        return false;
    }
    bool covers(Proof &q,const Box&b){
        check(last==b.mid[3]);
        for(int i=0;i<int(q.obs.size());i++){
            auto [j,t]=q.obs[i]; check(t==0||t==1);
            if(side(j,b,q.p)!=t){if(i)swap(q.obs[i],q.obs[0]);return false;}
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
    bool source(int j,int k,int sg,Box const& b,Seed p){
        return side(3*j+(k+2)%3,b,p)&&side(3*j+(k+1)%3,b,p)
             &&side(3*child(j,12+k)+k,b,p)&&side(3*child(j,k+3*sg)+k,b,p);
    }
    bool support(int j,int k,int sg,Box const& b,Seed p){
        if(!source(j,k,sg,b,p))return false;
        if(side(3*child(j,k+3*(1-sg))+k,b,p))return true;
        if(!source(child(j,12+k),k,sg^beta,b,p))return false;
        if(!centerAllowed(j,(k+1)%3,b,p)&&!centerAllowed(j,(k+2)%3,b,p))return false;
        for(int h:{(k+1)%3,(k+2)%3}){
            if(!source(j,h,1-sg,b,p))continue;
            if(source(child(j,12+h),h,(1-sg)^beta,b,p))return true;
        }
        return false;
    }
    bool coarse(Box const& b,Seed p){
        for(int sg:{0,1})if(support(nodes[0].child[6+3*sg],0,sg,b,p))return true;
        for(int sg:{0,1}){
            if(support(0,1,sg,b,p)||support(0,2,sg,b,p))continue;
            if(!support(nodes[0].child[12],0,sg^beta,b,p))return false;
        }
        return true;
    }
    void split(Box b,int depth){
        if(abs(b.mid[0])+abs(b.mid[4])>5*H/4+b.rad[0]+b.rad[4]){
           leaves++;bydepth[0]++;return;
        }
        choose(b.mid[3]);
        int r=max_element(b.rad.begin(),b.rad.end())-b.rad.begin();
        if(b.rad[r]<4*b.rad[3])r=3;
        I w=b.rad[r];
        if(r==3)w*=4;
        if(w<H/4&&nearby(b)){leaves++;bydepth[1]++;return;}
        if(w<H/4&&known(b)){leaves++;bydepth[recent[0].layer]++;return;}
        if(w<H/8&&divide(b)){leaves++;dual++;return;}
        Box probe=b;
        if(depth<64)for(I& z:probe.rad)z/=12;
        bool quick=(w<=H/4 && nearby(probe));
        if((!quick||depth%5==0) && w<3*H/2){
            if(w>H/4){
                for(int l=0;l<12;l++)if(!coarse(b,seeds[l])){leaves++;bydepth[0]++;return;}
            }else if(geometric(b)){leaves++;bydepth[0]++;return;}
        }
        if(100*w<12*H){
            bool weak=quick||known(probe);
            if(!weak&&geometric(probe))weak=true;
            if(!weak){
                bool done=false;
                for(int d=2;d<=levels&&!done;d++){
                    if(1000*w>=(d==2?120:d==3?60:d==4?20:6)*H)continue;
                    int limit=depth<40?12:depth<48?48:depth<56?112:int(seeds.size());if(d==4&&depth<35)limit=min(limit,4);
                    if(d==5&&depth<48)limit=min(limit,12);
                    for(int l=0;l<limit;l++){
                       Seed z=seeds[l];
                       if(!possible(d,probe,z,true)||(depth>=60&&l<(n/2+1)*3&&!possible(d,probe,z,false))){
                            if(covers(recent[0],b)){leaves++;bydepth[d]++;return;}
                            done=true;break;
                       }
                    }
                }
            }
        }
        if(depth>=maxdepth||b.rad[r]%2){
            leaves++;fail++;
            if(levels==4)throw Unresolved{};
            fprintf(stderr,"open at (%lld,%lld,%lld,%lld), e=%lld, maximum width %lld\n",
                    (long long)b.mid[0],(long long)b.mid[1],(long long)b.mid[2],
                    (long long)b.mid[3],(long long)b.mid[4],(long long)w);
            throw logic_error("unresolved parameter box");
        }
        b.rad[r]/=2;
        b.mid[r]-=b.rad[r];split(b,depth+1);
        b.mid[r]+=2*b.rad[r];split(b,depth+1);
    }
    bool run(int j,int m){
        fillSmall(); I a=(2*j+1)*H/(2*m);
        split({{0,0,0,a,0},{5*H/4,9*H/4,9*H/4,H/(2*m),5*H/4}},0);
        printf("beta=%d angle=%d/%d  boxes=%lld  unresolved=%lld  proofs=%lld  excluded=",
               beta,j,m,(long long)leaves,(long long)fail,(long long)certs);
        for(auto x:bydepth)printf(" %lld",(long long)x);
        printf("  dual=%lld\n",(long long)dual);fflush(stdout);
        I total=dual;for(auto u:bydepth)total+=u;check(total==leaves);
        return fail==0;
    }
};
int main(int argc,char** argv){
    check(argc==1 || argc==4);
    int b=argc>1?atoi(argv[1]):0;
    int j=argc>1?atoi(argv[2]):0;
    int t=argc>1?atoi(argv[3]):64;
    check((b==0||b==1)&&j>=0&&j<t&&t<=64);
    for(int beta=b;beta<(argc>1?b+1:2);beta++)for(int k=j;k<t;k++){
        try{
            if(k==27&&beta==0)throw Unresolved{};
            if(!Verify<4>(7,beta).run(k,64))return 1;
        }catch(Unresolved const&){
            if(!Verify<5>(7,beta).run(k,64))return 1;
        }
    }
    return 0;
}
