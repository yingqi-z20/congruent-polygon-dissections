// 定理 35。正奇数边形的五等分，三个同心组角度成等差。
// C++17，使用有符号 128 位整数。局部赋值与 verify_ap.cpp 相同。
// 参数递归和观测证书改编自 ../five/h3/{verify.cpp,search.hpp,exact.hpp}。
// Finder 的浮点搜索只用于提议，接受时重新检查整个有限树和每条观测的严格余量。
#include <array>
#include <vector>
#include <algorithm>
#include <numeric>
#include <utility>
#include <cmath>
#include <complex>
#include <cstdint>
#include <cstdlib>
#include <cstdio>
#include <stdexcept>
#include <map>
using namespace std;
using C=complex<double>;
using I=int64_t;
using W=__int128_t;
using K=uint64_t;
constexpr double pi=3.14159265358979323846;
constexpr int MAXD=8;
constexpr I U=I(1)<<30,H=I(1)<<23;
#define must(x) do{if(!(x)){fprintf(stderr,"fail %s:%d %s\n",__FILE__,__LINE__,#x);throw logic_error("invalid certificate");}}while(0)
struct Obs{K id;int k,need,plane;};
struct Point{I x,y;int vertex=-1;};
// 四组 h 个二值变量依次为 P^+, P^-, w^+, w^-。掩码 1、2、3 依次允许零、一、两者。
struct Pattern{
    int h,step,beta;
    // mask[k] 的六位列出 P 的非对称轨道中使该变量取一的情形。
    int mask[128]{};
    Pattern(int h,int step,int beta):h(h),step(step),beta(beta){
        must(h>=9&&h<=60&&h%3==0&&step>0&&2*step<h&&gcd(step,h)==1);
        must(beta==0||(beta==1&&h%6==0));
        int cnt=0;
        for(int x=-1;x<=1;x++)for(int y=-1;y<=1;y++)if(x||y){
            vector<int> v={x,y};
            while(int(v.size())<h+2){
                int k=v.size();v.push_back((beta?1:-1)*v[k-1]-v[k-2]);
            }
            if(any_of(v.begin(),v.end(),[](int a){return abs(a)>1;}))continue;
            must(v[h]==x&&v[h+1]==y);
            int bit=1<<cnt++;
            for(int k=0;k<h;k++){
                int a=int(v[(k+h-1)%h]>0)+int(v[k+1]>0)+int((beta?-1:1)*v[k]>0);
                int b=int(v[(k+h-1)%h]<0)+int(v[k+1]<0)+int((beta?-1:1)*v[k]<0);
                must(a==1&&b==1);
                if(v[k]>0)mask[k]|=bit;
                if(v[k]<0)mask[h+k]|=bit;
            }
        }
        must(cnt==6);
    }
    struct Data{
        int req[64],child[256];
        Data(){fill(req,req+64,3);fill(child,child+256,3);}
    };
    bool can(const Data& d)const{
        // 对称轨道以前两项为状态。zz、zo、oz 分别存储能到达 00、01、10 的各起点。
        int zz=1,zo=2,oz=4,spec=63;
        for(int k=0;k<h;k++){
            int x=d.child[2*h+k],y=d.child[3*h+k],p=d.req[k];
            bool zero=(x&1)&&(y&1);
            bool one=((x&1)&&(y&2))||((x&2)&&(y&1));
            bool L0=((p&1)&&zero)||((p&2)&&one);
            bool L1=(p&2)&&zero;
            if(!L1)spec=0;
            else for(int j:{k,h+k}){
                if(!(d.child[j]&1))spec&=mask[j];
                if(!(d.child[j]&2))spec&=~mask[j];
            }
            int q=d.child[k]&d.child[k+h];
            int aa=(L0&&(q&1)?zz:0)|(L1&&(q&1)?oz:0);
            int bb=L1&&(q&1)?zz:0;
            int cc=L1&&(q&2)?zo:0;
            zz=aa;zo=bb;oz=cc;
            if(!(zz||zo||oz||spec))return false;
        }
        return (zz&1)||(zo&2)||(oz&4)||spec;
    }
    bool impossible(const vector<Obs>& obs)const{
        // 未给出严格观测的点一律视为未知。路径以 256 为底，不作跨支合并。
        map<K,Data> tree;
        tree[0];
        for(Obs r:obs){
            must(r.k>=0&&r.k<h&&unsigned(r.need)<=1);
            tree[r.id].req[r.k]&=1<<r.need;
            for(K x=r.id;x;x/=256)tree[x/256];
        }
        for(auto it=tree.rbegin();it!=tree.rend();++it){
            K i=it->first;Data& d=it->second;
            if(!i)return !can(d);
            int k=int(i%256)-1;must(k>=0&&k<4*h);
            int back=(k+2*h)%(4*h);
            must(d.child[back]==3);
            int m=0;
            for(int x:{1,2}){
                d.child[back]=x;
                if(can(d))m|=x;
            }
            if(!m)return true;
            tree[i/256].child[k]=m;
        }
        return false;
    }
};
// 从反向传播、逐层枚举和按赋值找冲突三种方法中选择，结果只用于生成观测。
struct Finder:Pattern{
    int n;
    double ap,c,eps;
    C w[64],r[2],t[2],normals[64];
    vector<Obs> obs;
    Finder(int n,int h,int step,int beta):Pattern(h,step,beta),n(n){
        must(n>=5&&n<=50);
        ap=cos(pi/n);
        for(int i=0;i<n;i++)normals[i]=polar(1.,-pi*(2*i+1)/n);
        for(int k=0;k<h;k++)w[k]=polar(1.,2*pi*k*step/h);
    }
    void start(double a,double x,double y,double f,double d){
        c=a;t[0]={x,y};t[1]={x,-y};r[0]=polar(1.,pi*f);r[1]=conj(r[0]);eps=d;
    }
    struct Q{C z;int d;K id;int back;};
    Q child(Q q,int e){
        int k=e%h,j=(e/h)&1;
        C a=t[j]*conj(w[k]);
        return {e<2*h?r[j]*q.z+a:r[j^1]*(q.z-a),q.d-1,q.id*256+(e+1),(e+2*h)%(4*h)};
    }
    template<bool T>bool see(Q q,int k,int need){
        double e=(!q.id&&k==0)?0.000002:eps;
        C x=c+w[k]*q.z;
        int plane=-1;
        double m=norm(x);
        if(m<(ap-e)*(ap-e)){
            if(!need)return false;
        }else if(!T&&m>(1+2*e)*(1+2*e)){
            return !need;
        }else{
            double d=-5;
            for(int l=0;l<n;l++){
                double z=real(x*normals[l]);
                if(z>d)d=z,plane=l;
            }
            if(need?d>=ap-e:d<=ap+e)return false;
        }
        if(T)obs.push_back({q.id,k,need,plane});
        return true;
    }
    template<bool T>bool noEdge(Q q,int e,int v){
        if(!q.d||q.back==e)return false;
        int k=e%h,j=(e/h)&1;
        Q z=child(q,e);
        if(e>=2*h){
            if(!v)return false;
            return noP<T>(z,k,j);
        }
        int mate=2*h+(j^1)*h+k;
        if(v){
            if(see<T>(z,k,0))return true;
            if(z.d>=2&&noEdge<T>(z,mate,0))return true;
            return false;
        }
        if(!z.d)return false;
        size_t before=T?obs.size():0;
        if(see<T>(z,k,1)&&noEdge<T>(z,mate,1)&&noY<T>(z,k))return true;
        if(T)obs.resize(before);
        return false;
    }
    template<bool T>bool noP(Q q,int k,int j){
        int a=(k+h-1)%h,b=(k+1)%h;
        if(see<T>(q,k,0)||see<T>(q,a,0)||see<T>(q,b,0))return true;
        if(!q.d)return false;
        if(noEdge<T>(q,j*h+k,1))return true;
        if(q.d>=1){
            for(int s:{a,b,k})for(int v:{2,3})if(noEdge<T>(q,s+v*h,0))return true;
        }
        size_t before=T?obs.size():0;
        if(noEdge<T>(q,(j^1)*h+k,1)){
            int spec=mask[j*h+k];
            for(int l=0;l<h;l++){
                if(see<T>(q,l,0))return true;
                for(int i:{l,l+h})if((mask[i]&spec)&&noEdge<T>(q,i,1)){
                    spec&=~mask[i];if(!spec)return true;
                }
            }
        }
        if(T)obs.resize(before);
        return false;
    }
    template<bool T>bool noY(Q q,int k){
        size_t before=T?obs.size():0;
        for(int j:{0,1}){
            if(noP<T>(q,k,j^beta)&&noP<T>(q,(k+1)%h,j)&&noP<T>(q,(k+h-1)%h,j))return true;
            if(T)obs.resize(before);
        }
        return false;
    }
    template<bool T>bool find(Point p,int d){
        if(T)obs.clear();
        Q q={C(double(p.x)/H-c,double(p.y)/H),d,0,-1};
        return see<T>(q,0,1)&&noEdge<T>(q,2*h,1)&&noEdge<T>(q,3*h,1)&&noY<T>(q,0);
    }
    bool search(Point p,int d){return find<false>(p,d)&&find<true>(p,d);}
    // 与局部赋值相容时，返回一个解中全部取一的变量。
    bool witness(const Data& d,int list[],int& used)const{
        int allowed[64],out[64];
        int spec=63;
        for(int k=0;k<h;k++){
            int x=d.child[2*h+k],y=d.child[3*h+k],p=d.req[k];
            bool zero=(x&1)&&(y&1);
            bool one=((x&1)&&(y&2))||((x&2)&&(y&1));
            bool L0=((p&1)&&zero)||((p&2)&&one);
            bool L1=(p&2)&&zero;
            allowed[k]=L0+2*L1;
            if(!L1)spec=0;
            else for(int j:{k,h+k}){
                if(!(d.child[j]&1))spec&=mask[j];
                if(!(d.child[j]&2))spec&=~mask[j];
            }
            if(L0)out[k]=(p&1)&&zero?-1:((x&2)&&(y&1)?2*h+k:3*h+k);
        }
        int route[64][3];
        for(int start:{0,1,2}){
            int v=1<<start;
            for(int i=0;i<h&&v;i++){
                int u=0,q=d.child[i]&d.child[h+i],l=allowed[i];
                if((q&1)&&(v&4)&&(l&2))u|=1,route[i][0]=2;
                if((q&1)&&(v&1)&&(l&1))u|=1,route[i][0]=0;
                if((q&1)&&(v&1)&&(l&2))u|=2,route[i][1]=0;
                if((q&2)&&(v&2)&&(l&2))u|=4,route[i][2]=1;
                v=u;
            }
            if(v&(1<<start)){
                int a=start;
                used=0;
                for(int i=h-1;i>=0;i--){
                    int b=route[i][a];
                    if(a==2){list[used++]=i;list[used++]=h+i;}
                    if(!a&&!b&&out[i]>=0)list[used++]=out[i];
                    a=b;
                }
                return true;
            }
        }
        if(spec){
            int bit=spec&-spec;
            used=0;
            for(int i=0;i<2*h;i++)if(mask[i]&bit)list[used++]=i;
            return true;
        }
        return false;
    }
    int state(Q q,int k,Obs& out){
        double e=(!q.id&&k==0)?0.000002:eps;
        C x=c+w[k]*q.z;
        double m=norm(x);
        if(m<(ap-e)*(ap-e)){out={q.id,k,1,-1};return 2;}
        double d=-5;int plane=-1;
        for(int l=0;l<n;l++){
            double z=real(x*normals[l]);
            if(z>d)d=z,plane=l;
        }
        if(d>ap+e){out={q.id,k,0,plane};return 1;}
        if(d<ap-e){out={q.id,k,1,-1};return 2;}
        return 3;
    }
    int budget;
    bool forbid(Q q){
        if(--budget<0)return false;
        if(q.back>=0){
            int k=q.back%h;
            if(see<true>(q,k,0))return true;
            if(q.back<2*h&&(see<true>(q,(k+h-1)%h,0)||see<true>(q,(k+1)%h,0)))return true;
        }
        if(!q.d)return false;
        Data d;
        Obs rows[64];
        for(int k=0;k<h;k++)d.req[k]=state(q,k,rows[k]);
        if(q.back>=0)d.child[q.back]=2;
        size_t base=obs.size(),lo[256],hi[256];
        bool asked[256]={};
        int list[256],used;
        while(witness(d,list,used)){
            bool changed=false;
            for(int j=0;j<used;j++){
                int e=list[j];
                if(e==q.back||asked[e])continue;
                asked[e]=true;
                lo[e]=obs.size();
                if(forbid(child(q,e))){
                    hi[e]=obs.size();d.child[e]=1;
                    changed=true;break;
                }
            }
            if(!changed){obs.resize(base);return false;}
        }
        size_t k0=base;
        for(int e=0;e<4*h;e++)if(d.child[e]==1){
            d.child[e]=3;
            if(can(d)){
                d.child[e]=1;
            }else hi[e]=lo[e];
        }
        vector<Obs> extra;
        for(int e=0;e<4*h;e++)if(d.child[e]==1)for(size_t s=lo[e];s<hi[e];s++)extra.push_back(obs[s]);
        obs.resize(k0);
        obs.insert(obs.end(),extra.begin(),extra.end());
        for(int k=0;k<h;k++)if(d.req[k]!=3){
            int a=d.req[k];d.req[k]=3;
            if(can(d)){d.req[k]=a;obs.push_back(rows[k]);}
        }
        return true;
    }
    bool direct(Point p,int d){
        obs.clear();
        budget=d<=2?2400:9000;
        return forbid({C(double(p.x)/H-c,double(p.y)/H),d,0,-1});
    }
    int available(Data& d,int k){
        if(k<0)return can(d)?3:0;
        int m=0;
        for(int t:{1,2}){
            d.child[k]=t;
            if(can(d))m|=t;
        }
        d.child[k]=3;
        return m;
    }
    template<bool T>int branch(Q q){
        if(!q.d){
            int k=q.back%h;
            if(see<T>(q,k,0))return 1;
            if(q.back<2*h&&(see<T>(q,(k+1)%h,0)||see<T>(q,(k+h-1)%h,0)))return 1;
            return 3;
        }
        Data d;
        Obs rows[64];
        for(int k=0;k<h;k++)d.req[k]=state(q,k,rows[k]);
        for(int e=0;e<4*h;e++)if(e!=q.back){
            d.child[e]=branch<false>(child(q,e));
            if(!d.child[e]){
                if(T)must(!branch<true>(child(q,e)));
                return 0;
            }
        }
        int m=available(d,q.back);
        if(T&&m!=3){
            for(int e=0;e<4*h;e++)if(d.child[e]!=3){
                int a=d.child[e];d.child[e]=3;
                if(available(d,q.back)!=m){
                    d.child[e]=a;
                    must(branch<true>(child(q,e))==a);
                }
            }
            for(int k=0;k<h;k++)if(d.req[k]!=3){
                int a=d.req[k];d.req[k]=3;
                if(available(d,q.back)!=m){
                    d.req[k]=a;
                    obs.push_back(rows[k]);
                }
            }
        }
        return m;
    }
    bool bidir(Point p,int d){
        Q q={C(double(p.x)/H-c,double(p.y)/H),d,0,-1};
        obs.clear();
        if(branch<false>(q))return false;
        must(!branch<true>(q));
        return true;
    }
};
struct Box{
 array<I,4> m,d;
 I maxab(int k)const{return abs(m[k])+d[k];}
};
struct Trig{
 int n,h,step,L,base;
 I a;
 mutable vector<int32_t> vals;
 static I cosine(I j,I n){
   j%=12*n;if(j<0)j+=12*n;
   if(j>6*n)j=12*n-j;
   if(j>3*n)return -cosine(6*n-j,n);
   constexpr I M=I(1)<<40;
   I x=I(W(3141592653589793LL)*j*M/(W(6000000000000000LL)*n));
   I y=I(W(x)*x/M),s=M,c=M;
   for(int k=1;k<=10;k++){
      c=I(W(c)*y/(W(M)*(2*k-1)*(2*k)));
      s+=(k%2?-c:c);
   }
   return s/(M/U);
 }
 Trig(const Finder& f,I a):n(f.n),h(f.h),step(f.step),L(lcm(12*n,h)),base(L/(12*n)),a(a){
   must(n>=5&&n<=50&&a>=0&&a<=H&&L<=12000);
   vals.assign((2*MAXD+1)*L,INT32_MIN);
 }
 I cs(int j,int i=0)const{
   must(abs(i)<=MAXD);
   j%=L;if(j<0)j+=L;
   auto &x=vals[(i+MAXD)*L+j]; if(x==INT32_MIN)x=int32_t(cosine(j*H+I(i)*L/2*a,n*base*H));return x;
 }
};
// 半平面的支持距离乘 U H。v 表示待定角除以 π。
// 先在角度中心对 (c,x,y) 写为仿射形式，再对 v 用一阶展开包住误差。
struct Plane{
 I z=0,zc=0,zx=0,zy=0;
 I g=0,gc=0,gx=0,gy=0;
 int ap=0,at=0;
 bool covers(const Box& b,I h)const{
    I m=z+zc*b.m[0]+zx*b.m[1]+zy*b.m[2];
    I r=2048*H+abs(zc)*b.d[0]+abs(zx)*b.d[1]+abs(zy)*b.d[2];
    if(m<=r)return false;
    I t=abs(g+gc*b.m[0]+gx*b.m[1]+gy*b.m[2])
       +abs(gc)*b.d[0]+abs(gx)*b.d[1]+abs(gy)*b.d[2];
    if(W(t)*h>=W(m-r)*H)return false;
    I d2=ap*(2*H+b.maxab(0))+at*(b.maxab(1)+b.maxab(2));
    return 2*W(H)*(W(m-r)*H-W(t)*h)>W(d2)*U*h*h;
 }
 // 只用于选择二分的坐标，不参与证书的接受判定。
 int axis(const Box& b,I h)const{
    I t=abs(g+gc*b.m[0]+gx*b.m[1]+gy*b.m[2])
       +abs(gc)*b.d[0]+abs(gx)*b.d[1]+abs(gy)*b.d[2];
    I d2=ap*(2*H+b.maxab(0))+at*(b.maxab(1)+b.maxab(2));
    W weight[]={(W(abs(zc))*H+W(abs(gc))*h)*b.d[0],
                (W(abs(zx))*H+W(abs(gx))*h)*b.d[1],(W(abs(zy))*H+W(abs(gy))*h)*b.d[2],
                (W(t)+W(d2)*U*h/H)*b.d[3]*3};
    return int(max_element(weight,weight+4)-weight);
 }
 Plane(const Trig& a,Point p,Obs r,int l){
   int n=a.n;
   must(abs(p.x)<=H&&abs(p.y)<=H&&l>=0&&l<n);
   int normal=(12*l+6)*a.base,ang=a.L/a.h*a.step*r.k-normal;
   int s=r.need?-1:1,i=0;
   int cnt=0,prev=-3;
   // 从观测处逆行至种子。i 是后缀路径中 u 的净次数。
   for(K code=r.id;code;code/=256){
      int e=int(code%256)-1;
      must(++cnt<=MAXD&&e>=0&&e<4*a.h&&(e+2*a.h)%(4*a.h)!=prev);
      prev=e;
      int w=e<2*a.h?1:-1,j=(e%(2*a.h)<a.h?1:-1);
      int v=i+(e>=2*a.h?w*j:0);
      int k=ang-a.L/a.h*a.step*(e%a.h);
      I c=a.cs(k,v),d=a.cs(k+a.L/4,v);
      zx+=s*w*c;zy+=s*w*j*d;
      gx+=s*w*v*d;gy-=s*w*j*v*c;
      at+=v*v;
      i+=w*j;
   }
   I c=a.cs(ang,i),d=a.cs(ang+a.L/4,i);
   z=s*(p.x*c+p.y*d-H*a.cs(6*a.base));
   zc=s*(a.cs(normal)-c);
   g=s*i*(p.x*d-p.y*c);
   gc=-s*i*d;
   if(p.vertex>=0){
       must(p.vertex<n);
       int arg=ang+12*a.base*p.vertex;
       z=s*H*(a.cs(arg,i)-a.cs(6*a.base));
       g=s*i*H*a.cs(arg+a.L/4,i);
   }
   ap=i*i;
 }
};
struct Cert{
 vector<Plane> p;
 Point seed{};I angle;
 bool covers(const Box& b)const{
   I rad=abs(b.m[3]-angle)+b.d[3];
   if(rad>H/4)return false;
   I h=(315*rad+99)/100;
   for(auto& line:p)if(!line.covers(b,h))return false;
   return true;
 }
 int axis(const Box& b)const{
   I rad=abs(b.m[3]-angle)+b.d[3];
   if(rad>H/4)return 3;
   I h=(315*rad+99)/100;
   for(auto& line:p)if(!line.covers(b,h))return line.axis(b,h);
   return 3;
 }
 bool make(const Pattern& F,const Trig& t,Point z,const vector<Obs>& obs,const Box &test){
   must(z.vertex<0&&F.h==t.h&&F.step==t.step);
   must(!obs.empty()&&F.impossible(obs));
   p.clear();angle=t.a;seed=z;
   for(auto r:obs)if(!r.need)p.emplace_back(t,z,r,r.plane);
   for(auto r:obs)if(r.need)for(int l=0;l<t.n;l++)p.emplace_back(t,z,r,l);
   return covers(test);
 }
};
#include <deque>
#include <random>
#include <memory>
#include <cstdlib>
#include <ctime>
struct Cover{
    int n;
    I low=-2*H;
    vector<Point> seeds;
    deque<Cert> known;
    Finder s;
    mt19937_64 rnd{0x24913};
    unique_ptr<Trig> tab;
    I leaves=0,made=0,thin=0,attempt[12]{},hits[12]{};
    Cover(int a,int h,int step,int beta):n(a),s(n,h,step,beta){
       // 小步长时，p_0 顶点不能属于 Y，p_{(n-1)/2} 负转一步必须留在母图内。
       if(step*n<h){
          I b=n*h;
          I top=Trig::cosine(3*b-6*(h-step*n),b)-2;
          I bottom=Trig::cosine(3*b-6*(2*h-step*n),b)+2;
          must(top>0&&bottom>0);
          low=H*top/bottom;
       }
       for(int f:{0,4,2,6,1,3,5,7})for(int i=0;i<=n/2;i++){
          C p=double(H-128)*polar(1.,2*pi*i/n)*((8.-f)+double(f)*polar(1.,2*pi/n))/8.;
          seeds.push_back({lround(p.real()),lround(p.imag())});
       }
       for(int j=0;j<12000;j++){
          double radius=H*sqrt(double(rnd()%100000+1)/100000.);
          double phi=pi*double(rnd()%100000)/100000.;
          C p=polar(radius,phi);
          seeds.push_back({lround(p.real()),lround(p.imag())});
       }
    }
    bool knownBox(const Box& b){
       for(int i=0;i<int(known.size());i++)if(known[i].covers(b)){
          if(i>0)swap(known.front(),known[i]);
          return true;
       }
       return false;
    }
    void init(const Box& b,double e){
       s.start(double(b.m[0])/H,double(b.m[1])/H,double(b.m[2])/H,double(b.m[3])/H,e);
    }
    int trial(Point p,int d,const Box& b,const Box& q){
       ++attempt[d];
       if(!(d==1?s.search(p,d):d<=4?s.bidir(p,d-1):s.direct(p,d-1)))return 0;
       Cert k;
       if(!tab||tab->a!=b.m[3])tab.reset(new Trig(s,b.m[3]));
       if(!k.make(s,*tab,p,s.obs,q))return 0;
       bool ok=k.covers(b);
       known.push_front(std::move(k));if(known.size()>256)known.pop_back();
       ++made;++hits[d];
       return ok?2:1;
    }
    // 若一个非对称轨道可接触顶点，必须至少有一种差值模式的全部点都在母图中。
    bool asym(const Box& b,const Box& q){
        Cert k;
        k.angle=b.m[3];
        ++attempt[0];init(b,0.);
        s.obs.clear();
        // t=0 检查 Y 接触，h>n 时内角已经过大。t=1 检查 X 接触。
        for(int t=int(s.h>n);t<=1;t++)for(int j=0;j<(t?n:(n+1)/2);j++){
            Finder::Q z={polar(1.,2*pi*j/n)-s.c,2,0,-1};
            if(t)z=s.child(z,2*s.h);
            int h=s.h, mask=t?s.mask[0]:63;
            int m=-1,u=-1;
            double d=0;
            for(int l=0;l<h;l++){
                C v=s.c+s.w[l]*z.z;
                for(int i=0;i<n;i++){
                    double a=real(v*s.normals[i])-s.ap;
                    if(a>d)d=a,m=l,u=i;
                }
            }
            if(d>0.0000001){
                s.obs.push_back({z.id,m,0,u});
                mask=0;
            }else for(int e=0;e<2*h&&mask;e++)if((s.mask[e]&mask)&&e!=z.back){
                if(s.see<true>(s.child(z,e),e%h,0))mask&=~s.mask[e];
            }
            if(mask)return false;
            if(!tab||tab->a!=b.m[3])tab.reset(new Trig(s,b.m[3]));
            // 用精确种子 p_j 复核每一种禁用模式。P_0^+ 取一恰表示接触 X 的顶点。
            must(z.id==K(t?2*h+1:0));
            int needed=t?s.mask[0]:63;
            for(auto r:s.obs){
                must(!r.need&&r.k>=0&&r.k<h);
                if(r.id==z.id)needed=0;
                else{
                    int e=int(r.id%256)-1;
                    must(r.id/256==z.id&&e>=0&&e<2*h&&r.k==e%h);
                    needed&=~s.mask[e];
                }
                k.p.emplace_back(*tab,Point{0,0,j},r,r.plane);
            }
            must(!needed);
            s.obs.clear();
        }
        if(!k.covers(q))return false;
        bool ok=k.covers(b);
        known.push_front(std::move(k));if(known.size()>256)known.pop_back();
        ++made;++hits[0];return ok;
    }
    int explore(const Box& b,I w){
       // q 是用于提议的同心小盒，任何接受仍须通过对 b 的完整复核。
       Box q=b;
       if(w>H/2300)for(I&r:q.d)r/=4;
       double e=min(.12,double(w)/H);
       int r=n/2+1;
       if(knownBox(q)){++thin;return 1;}
       if(w<=H/12&&asym(b,q))return 2;
       for(int it=0;it<2;it++){
           init(b,it?max(.000006,e*.23):e);
           for(int i=0;i<r*(it?3:1);i++){
              int f=trial(seeds[i],1,b,q);
              if(f)return f;
           }
           if(w>H/25)continue;
           for(int i=0;i<r*(it?3:1);i++){
              int f=trial(seeds[i],2,b,q);
              if(f)return f;
           }
           if(w>H/150)continue;
           for(int i=0;i<(w<H/550?(it?160:60):(it?15:5));i++){
              int f=trial(seeds[i],3,b,q);
              if(f)return f;
           }
           if(w>H/530)continue;
           for(int i=0;i<(w<H/1900?(it?90:44):(it?12:4));i++){
              int f=trial(seeds[i],4,b,q);
              if(f)return f;
           }
           if(w>H/3400)continue;
           for(int i=0;i<r;i++){
              int f=trial(seeds[i],5,b,q);
              if(f)return f;
           }
       }
       if(w<=H/5000){
           for(int i=0;i<(w<=H/15000?750:280);i++){
              int f=trial(seeds[8*r+i],3,b,q);if(f)return f;
           }
           for(int d=4;d<=4;d++)for(int i=0;i<240;i++){
              int f=trial(seeds[i],d,b,q);if(f)return f;
           }
       }
       return 0;
    }
    void show(const Box& b,int dep,I w){
       fprintf(stderr,"%lld depth %d w%lld made %lld thin %lld at %.7lf %.7lf %.7lf %.7lf s %.2lf\n",
       (long long)leaves,dep,(long long)w,(long long)made,(long long)thin,double(b.m[0])/H,double(b.m[1])/H,
       double(b.m[2])/H,double(b.m[3])/H,double(clock())/CLOCKS_PER_SEC);
    }
    void visit(Box b,int dep){
       if(b.d[0]-b.m[0]<low){++leaves;return;}
       int r=0;
       for(int i=1;i<4;i++)if(b.d[i]*(1+3*(i==3))>b.d[r]*(1+3*(r==3)))r=i;
       I w=b.d[r]*(1+3*(r==3));

       if(knownBox(b)){leaves++;return;}
       int status=explore(b,w);
       if(status==2){leaves++;return;}
       if(status){
          int j=known.front().axis(b);
          if(b.d[j]>4)r=j;
       }
       if(b.d[r]%2||w<=32){
           show(b,dep,w);
           throw logic_error("unresolved box");
       }
       b.d[r]/=2;
       b.m[r]-=b.d[r]; visit(b,dep+1);
       b.m[r]+=2*b.d[r]; visit(b,dep+1);
    }
    void run(int k,int m){
       must(k>=0&&k<m&&m<=H/2&&H%(2*m)==0);
       visit({{0,0,0,(2*k+1)*H/(2*m)},{H,2*H,H,H/(2*m)}},0);
       printf("n=%d h=%d step=%d beta=%d v=%d/%d boxes=%lld certificates=%lld",n,s.h,s.step,s.beta,k,m,(long long)leaves,(long long)made);
       for(int j=0;j<10;j++)if(attempt[j]||hits[j])printf(" %d:%lld/%lld",j,(long long)hits[j],(long long)attempt[j]);
       puts("");fflush(stdout);
    }
};
int main(int argc,char**argv){
  // 无参数时复核正十一边形全部情形。参数依次为 n h 步长 反射标志 [起始角带 [终止角带]]。
  if(argc==1){
     int n=11;
     for(int h=9;h<3*n;h+=3) for(int beta=0;beta<=int(h%6==0);beta++)
        for(int step=1;2*step<h;step++) if(gcd(step,h)==1)
           for(int k=0;k<16;k++)Cover(n,h,step,beta).run(k,16);
     return 0;
  }
  must(argc>=5&&argc<=7);
  int n=atoi(argv[1]),h=atoi(argv[2]),step=atoi(argv[3]),beta=atoi(argv[4]);
  int m=16,k=argc>5?atoi(argv[5]):0,t=argc>6?atoi(argv[6]):(argc>5?k+1:m);
  must(n>=5&&n<=50&&n%2==1&&0<=k&&k<t&&t<=m&&m<=H/2);
  for(int i=k;i<t;i++) Cover(n,h,step,beta).run(i,m);
}
