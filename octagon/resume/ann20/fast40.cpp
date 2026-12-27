#include "../../../post/generic.hpp"
#include <cmath>
#include <iomanip>
#include <sstream>
#include <set>
struct Seg{Z a,b;};
double det(Z x,Z y){return imag(y*conj(x));}
vector<Seg> regs(const Model&M,int g,Z offset=0.){
 vector<Seg>out;
 for(double r:{M.ra,M.rb,M.rc,M.rlo,M.rhi})if(r>1e-8)
    for(Z u:M.XN)out.push_back({offset+r*u*Z(1.,-tan(pi/M.m)),offset+r*u*Z(1.,tan(pi/M.m))});
 if(g>=M.p)for(Z v:M.PN){
   Z u=M.cosp*M.R*v*M.U[(g-M.p)%M.q0];
   out.push_back({offset+u*Z(1.,-tan(pi/M.n)),offset+u*Z(1.,tan(pi/M.n))});
 }
 return out;
}
template<class F> int degree(const Model&M,int g,F check){
 auto A=regs(M,g);
 for(int j:M.groups[g]){
   auto t=g<M.p?regs(M,M.end[j],-M.dirs[j]):regs(M,M.hue[j],M.dirs[j]);
   A.insert(A.end(),t.begin(),t.end());
 }
 int mn=999;
 for(auto [a,b]:A){
  Z w=b-a;if(abs(w)<1e-10)continue;
  vector<double> t{0.,1.};
  for(auto [c,d]:A){
    double den=det(w,d-c);if(abs(den)<1e-10)continue;
    double x=det(c-a,d-c)/den,y=det(c-a,w)/den;
    if(x>0&&x<1&&y>=-1e-10&&y<=1+1e-10)t.push_back(x);
  }
  sort(t.begin(),t.end());
  for(int i=1;i<t.size();++i)if(t[i]>t[i-1]+1e-8){
    for(int k:{-1,1}){
      Z x=a+w*Z((t[i]+t[i-1])*.5,k*1e-9);
      if(!M.valid(x,g))continue;
      int n=M.degree(x,g);
      mn=min(mn,n);
      if(n<2||!check(x,g,n))return min(n,1);
    }
  }
 }
 return mn;
}
void setup(Model&M,double d,double a,double b,double c,double s,double h,int i){
 M.initModel(8,40,10,8,1,1,0,0,2*i-5,d/cos(pi/8));
 M.shape(b,c);M.rlo=s;M.rhi=h;M.ra=a;
 M.apply(1.,0);
 M.initLayers(4,5);for(int k=0;k<40;k++)M.edge(M.U[k],k%4,k%5);
}
#ifndef LIB40
int main(int argc,char **argv){
 string line;
 int dep=argc>1?atoi(argv[1]):0,cap=argc>2?atoi(argv[2]):300;
 int cnt=0,G=0;
 while(getline(cin,line)){
   double a,b,c,d,s,h;int i;
   istringstream o(line);o>>i>>d>>a>>b>>c>>s>>h;Model M;setup(M,d,a,b,c,s,h,i);cnt++;M.take(8);if(!M.fast())continue;M.take(24,true);if(!M.fast())continue;
   set<pair<int,int>> seen;
   auto ok=[&](Z x,int g,int k){
      if(!dep||k>2)return true;
      Z u=x*polar(1.,-2*pi*floor(arg(x)*((g==0?10:8)/(2*pi)))/(g==0?10:8));
      auto r=seen.emplace(lround(u.real()*3000),lround(u.imag()*3000));if(!r.second)return true;
      return M.check(x,g,dep,500,cap)>=0;
   };
   int p=degree(M,0,ok);if(p<2)continue;
   int q=degree(M,M.p,ok);if(q<2)continue;G++;
   cout<<line<<" "<<p<<" "<<q<<endl;
 }
 cerr<<G<<"/"<<cnt<<endl;
}
#endif
