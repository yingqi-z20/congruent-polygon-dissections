// 正七边形五等分，按已证界的平移比例检验余下的实数尺度。
// 配合 verify_m42.py 使用，编译需要支持 __int128 的 C++17 编译器。
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <stdexcept>
#include <vector>
#include <deque>
#include <iostream>
#include <utility>
using namespace std;
using I=int64_t;using W=__int128_t;
constexpr I U=I(1)<<30,H=I(1)<<20;
constexpr int levels=5;
void check(bool f){if(!f)throw logic_error("internal error");}
int mod(int j,int m){j%=m;return j<0?j+m:j;}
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
struct Box{array<I,6> mid,rad;};
struct Seed{int a;I v;I off[84]={};};
struct Node{
    int rot=0,dep=0,back=-1,parent=-1;
    array<int,12> child{};
    struct Form{I coef[6]={};};
    array<Form,7> forms{};
    int type=2,down=3;
    array<int,12> masks{};
};
struct Proof{
 int id;int layer;vector<pair<int,int>> obs;
};
struct Verify{
 int k,z,w,beta;
 I tr[84];
 vector<Node> nodes;
 int count[levels]={};
 vector<Seed> seeds;
 deque<Proof> recent;
 I certs=0,leaves=0;
 I cs(int j){return tr[mod(j,84)];}
 Verify(int k,int z,int w,int beta):k(k),z(z),w(w),beta(beta){
    for(int j=0;j<84;j++)tr[j]=cosine(j,7);
    for(I v:{I(0),H/2-2,H/4-1})for(int j=0;j<=3;j++)seeds.push_back({j,v});
    for(int i:{1,3,5,6,7,9,11,13,15})for(int j=0;j<=3;j++)seeds.push_back({j,(H-4)*i/16});
    vector<Seed> old=seeds;
    seeds.clear();
    for(I len:{H-4,H-H/64,H-H/8,3*H/4,H/2,H/4,I(0)})for(Seed p:old){
       p.v=p.v*len/H;
       for(int j=0;j<84;j++)p.off[j]=cs(j+12*p.a)*(len-p.v)+cs(j+12*p.a+12)*p.v-cs(6)*H;
       seeds.push_back(p);
    }
    // 反向放置写成 S h，h 的角度为原角度系数的相反数。
    int ang[3]={k,z,beta?-w:w};
    nodes.push_back(Node{});
    for(int j=0;j<int(nodes.size());j++){
        Node t=nodes[j];count[t.dep]=j+1;
        if(t.dep+1==levels)continue;
        for(int b=0;b<12;b++)if(b!=t.back){
            int sign=b%6<3?1:-1,rev=b<6?1:-1;
            int a=2*ang[b%3]*sign,r=rev*a;

            Node h;
            h.dep=t.dep+1;h.back=(b+6)%12;
            h.rot=mod(t.rot+r,84);
            h.parent=j;nodes[j].child[b]=nodes.size();nodes.push_back(h);
        }
    }
    // 每个结点的测试点投影都是六个平移坐标的仿射函数。
    for(int j=1;j<int(nodes.size());j++){
       auto &t=nodes[j];
       for(int l=0;l<7;l++){
          auto &c=t.forms[l];
          for(int u=j;u;u=nodes[u].parent){
             int b=(nodes[u].back+6)%12;
             int sign=b%6<3?1:-1,rev=b<6?1:-1;
             int a=2*ang[b%3]*sign;
             int f=(rev==1?0:-a)+t.rot-nodes[u].rot-(12*l+6);
             int r=f+21;
             c.coef[2*(b%3)]+=cs(f)*rev;
             c.coef[2*(b%3)+1]+=rev*sign*cs(r);
          }
       }
    }
 }
 // 返回 0 为全盒在外，1 为全盒在内，2 表示保留两种可能。
 int side(int j,const Box& b,Seed const& p){
    auto &t=nodes[j];bool in=true;
    for(int l=0;l<7;l++){
       auto &f=t.forms[l];int a=t.rot-(12*l+6);if(a<0)a+=84;
       I value=p.off[a];
       I d=1024*H;
       for(int k=0;k<6;k++){
          value+=f.coef[k]*b.mid[k];
          d+=abs(f.coef[k])*b.rad[k];
       }
       if(value>d)return 0;
       if(value>=-d)in=false;
    }
    return in?1:2;
 }
 // 第 0..5 条边是两侧各自相同的三条出边。6..11 是两侧的三条入边。
 bool local(int j){
    auto &t=nodes[j];auto &a=t.masks;
    int A=a[0]&a[1]&a[2],B=a[3]&a[4]&a[5];
    if(!A||!B)return false;
    auto checkin=[&](int k){
       bool zero=true,one=false;
       for(int l=k;l<k+3;l++){
          int i=beta&&l%3==2?(l<9?l+3:l-3):l;
          one=(one&&(a[i]&1))||(zero&&(a[i]&2));
          zero=zero&&(a[i]&1);
       }
       return int(zero)+2*int(one);
    };
    int C=checkin(6)&checkin(9);
    if((A&B&C&1)&&t.type!=1)return true;
    if(t.type==0)return false;
    if((A&B&1)&&(C&2))return true;
    return (C&1)&&(((A&2)&&(B&1))||((A&1)&&(B&2)));
 }
 int infer(int j){
   auto &t=nodes[j];int k=t.back;
   if(k<0)return local(j)?3:0;
   t.masks[k]=1;int u=local(j);
   t.masks[k]=2;if(local(j))u|=2;
   t.masks[k]=3;return u;
 }
 bool propagate(int level,int& conflict){
    int lim=count[level-1];
    for(int j=lim-1;j>=0;j--){
       auto &t=nodes[j];
       for(int k=0;k<12;k++){
           int v=t.child[k];t.masks[k]=v&&v<lim?nodes[v].down:3;
       }
       t.down=infer(j);
       if(!t.down){conflict=j;return false;}
    }
    return true;
 }
 void extract(int j,Proof& q){
    auto &t=nodes[j];int req=t.down;
    for(int k=0;k<12;k++){
       int a=t.masks[k];if(a==3)continue;
       t.masks[k]=3;
       if(infer(j)!=req){t.masks[k]=a;extract(t.child[k],q);}
    }
    int v=t.type;
    if(v!=2){
       t.type=2;
       if(infer(j)!=req){t.type=v;q.obs.emplace_back(j,v);}
    }
 }
 bool covers(Proof&q,const Box&b){
    auto &p=seeds[q.id];
    for(int t=0;t<int(q.obs.size());t++){
       auto [j,v]=q.obs[t];
       check(v==0||v==1);
       if(side(j,b,p)!=v){
          if(t)swap(q.obs[0],q.obs[t]);
          return false;
       }
    }
    return true;
 }
 bool possible(int level,const Box&b,int sid){
    auto &p=seeds[sid];int lim=count[level-1];
    for(int j=0;j<lim;j++)nodes[j].type=side(j,b,p);
    int conflict;
    if(propagate(level,conflict))return true;
    // 只保留推出冲突所需的观测，随后把其余观测置为未知并重新推导。
    Proof q{sid,level,{}};
    extract(conflict,q);check(covers(q,b));
    for(int j=0;j<lim;j++)nodes[j].type=2;
    for(auto [j,v]:q.obs)nodes[j].type=v;
    check(!propagate(level,conflict));certs++;
    recent.push_front(std::move(q));
    if(recent.size()>300)recent.pop_back();
    return false;
 }
 // 邻盒可以复用同一冲突证书，但全部观测须在当前盒重新核验。
 bool known(const Box&b){
    for(int j=0;j<int(recent.size());j++)if(covers(recent[j],b)){
       if(j)swap(recent[0],recent[j]);
       return true;
    }
    return false;
 }

 array<I,6> lo{},hi{};
 I floorU(W x)const{return I(x/U)-(x%U<0);}
 void cover(I m,I r){
    Box b;
    for(int j=0;j<6;j++){
       W a=W(m-r)*lo[j],b0=W(m-r)*hi[j],c=W(m+r)*lo[j],d=W(m+r)*hi[j];
       I lower=max(-2*H,floorU(min({a,b0,c,d})));
       I upper=min(2*H,-floorU(-max({a,b0,c,d})));
       if(lower>upper){leaves++;return;}
       b.mid[j]=(lower+upper)/2;
       b.rad[j]=max(upper-b.mid[j],b.mid[j]-lower);
    }
    if(known(b)){leaves++;return;}
    if(r<=H/4){
       for(int d=3;d<=levels;d++){
          int n=d<5?12:r<128?int(seeds.size()):r<8192?60:0;
          for(int i=0;i<n;i++)if(!possible(d,b,i)){leaves++;return;}
       }
    }
    if(r<=1)throw logic_error("scale interval not covered");
    cover(m-r/2,r/2);
    cover(m+r/2,r/2);
 }
 void run(int n){
    for(int line=0;line<n;line++){
       for(int j=0;j<6;j++){
          check(bool(cin>>lo[j]>>hi[j]));
          check(-1000000*U<=lo[j]&&lo[j]<=hi[j]&&hi[j]<=1000000*U);
       }
       cover(0,2*H);
    }
    cout<<"angles "<<k<<" "<<z<<" "<<w<<" beta="<<beta<<" lines="<<n
        <<" boxes="<<leaves<<" certificates="<<certs<<endl;
 }
};
int main(){
    int groups;
    check(bool(cin>>groups)&&groups>0);
    while(groups--){
       int a,b,c,t,n;
       check(bool(cin>>a>>b>>c>>t>>n));
       check(a>=0&&a<42&&b>=0&&b<42&&c>=0&&c<42&&(t==0||t==1)&&n>0);
       Verify(a,b,c,t).run(n);
    }
}
