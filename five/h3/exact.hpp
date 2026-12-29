#include "search.hpp"
// 独立的布尔复核。对每个只观察了部分内外关系的有限树，
// 从叶子向上传递父边的可能值。0、1 允许时，分别置位 1、2。
struct Local{
 struct Data{
  int req[3]={3,3,3};
  int child[12]={3,3,3,3,3,3,3,3,3,3,3,3};
  bool can(int active){
    for(int j=0;j<5;j++){
       int lo=j<3?active:1-active,hi=lo;
       for(int i=0;i<12;i++)if(j==(i>=6?i%3:3+i/3)){
          int t=child[i];
          if(!t)return false;
          lo+=t==2;hi+=t!=1;
       }
       int s=j<3?req[j]:2;
       if(!(((s&1)&&lo==0)||((s&2)&&lo<=1&&hi>=1)))return false;
    }
    return true;
  }
 };
 static bool impossible(const vector<Obs>& obs){
    map<K,Data> tree;
    tree[0]=Data{};
    for(Obs r:obs){
       must(r.k>=0&&r.k<3&&unsigned(r.need)<=1);
       tree[r.id].req[r.k]&=1<<r.need;
       for(K x=r.id;x;x/=16)tree[x/16];
    }
    for(auto it=tree.rbegin();it!=tree.rend();++it){
       K i=it->first;Data& d=it->second;
       if(!i)return !d.can(0)&&!d.can(1);
       int k=int(i%16)-1;must(k>=0&&k<12);
       int back=(k+6)%12;
       must(d.child[back]==3);
       int mask=0;
       for(int x:{1,2}){
          d.child[back]=x;
          if(d.can(0)||d.can(1))mask|=x;
       }
       if(!mask)return true;
       tree[i/16].child[k]=mask;
    }
    return false;
 }
};
struct Box{
 array<I,4> m,d;
 I maxab(int k)const{return abs(m[k])+d[k];}
};
struct Trig{
 int n;
 I a;
 vector<I> vals;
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
 Trig(int n,I a):n(n),a(a){
   must(n>=5&&n<=50&&a>=0&&a<=H);
   for(int i=-MAXD;i<=MAXD;i++)for(int j=0;j<12*n;j++)
      vals.push_back(cosine(j*H+I(i)*2*n*a,n*H));
 }
 I cs(int j,int i=0)const{
   must(abs(i)<=MAXD);
   j%=12*n;if(j<0)j+=12*n;
   return vals[(i+MAXD)*12*n+j];
 }
};
// 半平面的支持距离乘 U H。v 表示待定角除以 π/3。
// 先在角度中心对 (c,x,y) 写为仿射形式，再对 v 用一阶展开包住误差。
struct Plane{
 I z=0,zc=0,zx=0,zy=0;
 I g=0,gc=0,gx=0,gy=0;
 int ap=0,at=0;
#ifdef PRIME_TIGHT
 int allowance=2048;
#else
 static constexpr int allowance=2048;
#endif
 bool covers(const Box& b,I h)const{
    I m=z+zc*b.m[0]+zx*b.m[1]+zy*b.m[2];
    I r=allowance*H+abs(zc)*b.d[0]+abs(zx)*b.d[1]+abs(zy)*b.d[2];
    if(m<=r)return false;
    I t=abs(g+gc*b.m[0]+gx*b.m[1]+gy*b.m[2])
       +abs(gc)*b.d[0]+abs(gx)*b.d[1]+abs(gy)*b.d[2];
    if(W(t)*h>=W(m-r)*H)return false;
    I d2=ap*(2*H+b.maxab(0))+at*(b.maxab(1)+b.maxab(2));
    return 2*W(H)*(W(m-r)*H-W(t)*h)>W(d2)*U*h*h;
 }
 Plane(const Trig& a,Point p,Obs r,int l){
   int n=a.n;
   must(abs(p.x)<=H&&abs(p.y)<=H&&l>=0&&l<n);
   int normal=12*l+6,ang=4*n*r.k-normal;
   int s=r.need?-1:1,i=0;
   int cnt=0,prev=-3;
   for(K code=r.id;code;code/=16){
      int e=int(code%16)-1;
      must(++cnt<=MAXD&&e>=0&&e<12&&(e+6)%12!=prev);
      prev=e;
      int w=e<6?1:-1,j=(e%6<3?1:-1);
      int v=i+(e>=6?w*j:0);
      int k=ang-4*n*(e%3);
      I c=a.cs(k,v),d=a.cs(k+3*n,v);
      zx+=s*w*c;zy+=s*w*j*d;
      gx+=s*w*v*d;gy-=s*w*j*v*c;
      at+=v*v;
      i+=w*j;
   }
   I c=a.cs(ang,i),d=a.cs(ang+3*n,i);
   z=s*(p.x*c+p.y*d-H*a.cs(6));
   zc=s*(a.cs(normal)-c);
   g=s*i*(p.x*d-p.y*c);
   gc=-s*i*d;
   ap=i*i;
#ifdef PRIME_TIGHT
   // Value and derivative errors at path length cnt, h/H < 0.263.
   allowance=(10*(cnt+1)*(1000+263*cnt)+999)/1000;
#endif
 }
};
struct Cert{
 vector<Plane> p;
 Point seed{};I angle;
 bool covers(const Box& b){
   I rad=abs(b.m[3]-angle)+b.d[3];
   if(rad>H/4)return false;
   I h=(105*rad+99)/100;
   for(size_t j=0;j<p.size();++j)if(!p[j].covers(b,h)){
       if(j)swap(p[0],p[j]);
       return false;
   }
   return true;
 }
 bool make(const Trig& t,Point z,const vector<Obs>& obs,const Box &test){
   must(!obs.empty()&&Local::impossible(obs));
   p.clear();angle=t.a;seed=z;
   for(auto r:obs)if(!r.need)p.emplace_back(t,z,r,r.plane);
   for(auto r:obs)if(r.need)for(int l=0;l<t.n;l++)p.emplace_back(t,z,r,l);
   return covers(test);
 }
};
