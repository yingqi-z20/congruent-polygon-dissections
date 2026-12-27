#include "../../../post/generic.hpp"
#include <unordered_map>
#include <iomanip>
using A=array<long long,8>;
long long S(A t){unsigned long long s=0;for(auto k:t)s=s*34562048533267243ull+k;return s;}
struct R{int c;double r;A x,s,w;long long h,g;};
vector<R>g;
vector<int> rang(double l,double u,int mx){
 vector<int>p;
 for(int i=0;i<g.size();++i)if(g[i].r>=l&&g[i].r<=u&&g[i].c<=mx)p.push_back(i);
 return p;
}
long long n=0,n1=0,n2=0,n3=0,n4=0,n5=0;
void test(int ia,int ib,int ig,int ih,int ic,int id,int hl){
 n++;
 double d=3*g[id].r;double a=g[ia].r,b=g[ib].r,c=g[ic].r,s=g[ig].r,h=g[ih].r;
 if(c>0&&(b<=c+.04*d||s<=b+.05*d||h<=s+.045*d||a<=h+.075*d))return;
 if(b<=c+.01*d||s<=b+.04*d||h<=s+.025*d||a<=h+.09*d)return;
 n1++;
 for(int j=0;j<8;j++)if(g[ia].s[j]-g[ib].s[j]+g[ig].s[j]-g[ih].s[j]+g[ic].s[j]!=g[id].w[j])abort();
 for(int i=0;i<3;i++){
    Model M; M.initModel(8,40,10,8,1,1,0,0,2*i-5,d/cos(pi/8));
    M.shape(b,c);M.rlo=s;M.rhi=h;M.ra=a;
    M.apply(1.,0);
    M.initLayers(4,5);for(int k=0;k<40;k++)M.edge(M.U[k],k%4,k%5);
    M.take(18);if(!M.fast())continue;n2++;
    M.take(160,true);if(!M.fast())continue;n3++;
    if(M.halls(4,180,500,1000)<0)continue;n4++;
    if(hl&&M.halls(6,60,1300,6000)<0)continue;n5++;
    cout<<setprecision(15)<<i<<" "<<d<<" "<<a<<" "<<b<<" "<<c<<" "<<s<<" "<<h<<"  "<<ia<<" "<<ib<<" "<<ic<<" "<<ig<<" "<<ih<<" "<<id<<endl;
 }
}
int main(int argc,char **argv){
 R r;
 while(cin>>r.c>>r.r){
   for(int j=0;j<8;j++)cin>>r.x[j];
   for(int j=0;j<8;j++)cin>>r.s[j];
   for(int j=0;j<8;j++)cin>>r.w[j];
   r.h=S(r.s);r.g=S(r.w);g.push_back(r);
 }
 int kd=atoi(argv[1]),km=atoi(argv[2]),kc=atoi(argv[3]),hl=atoi(argv[4]);
 for(int id:rang(.814,1.8,kd)){
   double d=3*g[id].r;auto z=g[id].g;
   auto I=rang(.806*d,.9968*d,km),J=rang(.08*d,.48*d,km),K=rang(.32*d,.70*d,km),L=rang(.45*d,.87*d,km),C=rang(0,.30*d,kc);
   unordered_multimap<long long,int>u;u.reserve(I.size()*L.size());
   for(int a:I)for(int h:L)if(g[a].r>g[h].r+.09*d)u.emplace(g[a].h-g[h].h,a*50000+h);
   for(int b:J)for(int k:K){
     double x=g[b].r,y=g[k].r;
     if(y<=x+.04*d)continue;
     auto v=z+g[b].h-g[k].h;for(int c:C){
       double t=g[c].r;if(t>x-.01*d)continue;
       auto it=u.equal_range(v-g[c].h);for(auto w=it.first;w!=it.second;++w)test(w->second/50000,b,k,w->second%50000,c,id,hl);
     }
   }
 }
 cerr<<n<<" "<<n1<<" "<<n2<<" "<<n3<<" "<<n4<<" "<<n5<<endl;
}
