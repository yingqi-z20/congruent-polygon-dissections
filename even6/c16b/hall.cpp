#include "../c30d/hall.hpp"
#include <iostream>
#include <iomanip>
const double th=pi/8,co=cos(pi/16);
bool phase=getenv("PHASE");double height(Z z,int k=phase){
 return abs(z)*cos(remainder(arg(z)-th*(1-k)*.5,th))/co;
}
struct G:Layers{

 int s,k;
 vector<double> radii;
 vector<Z>X,Y;
 bool src(double v)const{
  for(int j=radii.size()-1;j>=0;j--)if(v>=radii[j])return (radii.size()-j)%2==0;
  return radii.size()%2;
 }
 virtual bool valid(Z z,int g)const override{
  double r=norm(z);
  if(r>1.)return false;
  if(r>co*co&&height(z)>1.)return false;
  for(int j=radii.size()-1;j>=0;j--){
   double t=radii[j]*radii[j];
   if(r>=t||(r>co*co*t&&height(z)>=radii[j]))return ((radii.size()-j)%2==0)==(g<p);
  }
  return bool(radii.size()%2)==(g<p);
 }
 void shape(vector<double> u){
  radii=u;X.clear();Y.clear();
  u.insert(u.begin(),0.);u.push_back(1.);
  for(int j=0;j+1<u.size();j++){
   double lo=u[j],hi=u[j+1];bool source=src((lo+hi)*.5);
   auto &w=source?X:Y;
   for(double t:{.000001,.999999,.42,.18,.7,.9,.05,.28,.55,.8}){
    int num=source?96:48;
    for(int i=0;i<num;i++){
     Z z=polar(1.,th*i/12);
     w.push_back(z*((lo+t*(hi-lo))/height(z)));
    }
   }
  }
 }

 void set(Z v,int sr,int cy){
  s=sr;k=cy;
  initLayers(8,4);
  for(int i=0;i<32;i++)edge((i/16?conj(v):v)*polar(1.,i*th),(i-sr*(i/16))%8,
      cy==4?i%2+2*(i/16):(i-cy*(i/16))%4);
 }
 int deg(Z x,int g)const{
  int d=0;for(int i:groups[g]){
   if(g<p)d+=valid(x+dirs[i],end[i]);else d+=valid(x-dirs[i],hue[i]);
  }
  return d;
 }

 bool many(Z x,int g)const{
  int k=0;
  if(g<p){for(int i:groups[g])if(valid(x+dirs[i],end[i])&&++k>=2)return true;}
  else{for(int i:groups[g])if(valid(x-dirs[i],hue[i])&&++k>=2)return true;}
  return false;
 }
 int leaves(Z x,int g)const{
   int k=0;
   if(g<p){
    for(int i:groups[g]){
      Z y=x+dirs[i];if(!valid(y,end[i]))continue;
      if(!many(y,end[i])&&++k>1)return 2;
    }
   }else{
    for(int i:groups[g]){
      Z y=x-dirs[i];if(!valid(y,hue[i]))continue;
      if(!many(y,hue[i])&&++k>1)return 2;
    }
   }
   return k;
 }
 int test(int h,int loops,int edge){
  int k=99;
  for(Z x:Y){k=min(k,deg(x,p));if(k<need)return -2;}
  for(Z x:X){k=min(k,deg(x,0));if(k<need)return -1;}
  for(Z x:Y)if(leaves(x,p)>1)return -6;
  for(Z x:X)if(leaves(x,0)>1)return -5;
  mt19937 rng(133);
  for(int j=0;j<loops;j++){
   Z x=j%2?Y[rng()%Y.size()]:X[rng()%X.size()];
   int r=check(x,j%2?p:0,h,edge,30000);
   if(r<0)return r;
  }
  return k;
 }
};
int main(int argc,char**argv){
 G g;int h=atoi(argv[1]),loops=atoi(argv[2]);g.need=atoi(argv[3]);

 int id,m,s,k;double t,phi;
 cout<<setprecision(14);
 while(cin>>id>>m){
  vector<double>u(m);for(auto&v:u)cin>>v;cin>>t>>phi>>s>>k;
  if(g.radii!=u)g.shape(u);
  g.set(polar(t,phi*pi/180),s,k);
  int r=g.test(h,loops,2000);
  if(r>0||getenv("ALL")){
    cout<<id<<' '<<m;for(auto v:u)cout<<' '<<v;cout<<' '<<t<<' '<<phi<<' '<<s<<' '<<k<<' '<<r<<endl;
  }
 }
}
