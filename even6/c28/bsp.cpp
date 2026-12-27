#include "base.h"
#include <map>
struct Poly{
 int n=0;
 C a[30];
 Poly()=default;
 explicit Poly(const P&p):n(p.size()){assert(n<29);copy(p.begin(),p.end(),a);}
 C mid()const{C s=0;for(int j=0;j<n;j++)s+=a[j];return s/double(n);}
 int cut(C u,double h,Poly&l,Poly&r)const{
  int flag=0;
  double t[30];for(int i=0;i<n;i++){
   t[i]=dot(u,a[i])-h;
   if(t[i]>tol)flag|=2;else if(t[i]<-tol)flag|=1;
  }
  if(flag!=3){assert(flag);return flag-1;}
  int x=0,y=0;
  for(int i=0,j=n-1;i<n;j=i++){
    if((t[i]>tol&&t[j]<-tol)||(t[i]<-tol&&t[j]>tol)){
      C w=a[j]+(a[i]-a[j])*(t[j]/(t[j]-t[i]));l.a[x++]=w;r.a[y++]=w;
    }
    if(t[i]<tol)l.a[x++]=a[i];
    if(t[i]>-tol)r.a[y++]=a[i];
  }
  assert(x>=3&&y>=3&&x<29&&y<29);
  l.n=x;r.n=y;return 2;
 }
 pair<double,double> range(C u)const{
  double mn=1e9,mx=-1e9;
  for(int j=0;j<n;j++){double x=dot(a[j],u);mn=min(mn,x);mx=max(mx,x);}
  return {mn,mx};
 }
};
struct Node{int k,l,r;double h;};
struct Rec{int k;V H;};
struct Line{C n;double h;};
struct Tran{Line e[28];int i,ix;};
C nml[56];
vector<Node> tree;
vector<Rec> cuts[4];
vector<array<int,8>>col;
int index0[56];
int nleaf=0,cutcount[4];
Matrix*mat;
bool readMode=false;
ifstream coef;
long long K;
struct Interval{double l,r;};
struct Local{double h;vector<Interval> seg;};
vector<Local>extra[14];
int insert(const Poly&p,int stage,int d=0);
int buildAux(const Poly&p,int k){
 for(;k<14;k++)if(!extra[k].empty()){
  auto [a,b]=p.range(u[k]);auto [ll,rr]=p.range(u[k+7]);auto&s=extra[k];
  auto it=lower_bound(s.begin(),s.end(),a+tol,[](auto&v,double x){return v.h<x;});
  for(;it!=s.end()&&it->h<b-tol;it++){
   bool hit=false;
   for(auto [l,r]:it->seg)if(l<rr&&ll<r){hit=true;break;}
   if(!hit)continue;
   Poly left,right;int w=p.cut(u[k],it->h,left,right);if(w<2)continue;
   int j=tree.size();tree.push_back({k*2,-1,-1,it->h});
   int l=buildAux(left,k),r=buildAux(right,k);
   tree[j].l=l;tree[j].r=r;return j;
  }
 }
 int pos=col.size();col.push_back({});
 C x=p.mid();assert(!region(x));
 ++nleaf;
 k=0;int list[8],length=0;
 for(int i=0;i<56;i++)if(!c(i)){
   bool yes=region(x+step[i])==1;
   if(yes)list[length++]=col[pos][k]=++mat->N;
   if(readMode){
     long long t=0;if(yes)assert(coef>>t);assert(0<=t&&t<=K);
     printf("%lld ",t);
   }
   k++;
 }
 assert(length>=1);mat->emit(list,length);
 if(readMode){
   C a=p.a[p.n-1];
   for(int j=0;j<p.n;j++){
    C b=p.a[j];int t=lround(arg((b-a)/J)*2/th);t=(t+56)%28;
    assert(abs(dot((b-a)/abs(b-a),nml[t]))<2e-5);
    printf(" %d %d %.16g",t%2,t/2,dot(b,nml[t]));a=b;
   }
   printf("\n");
 }
 return -pos-1;
}
int insert(const Poly&p,int stage,int d){
 auto &v=cuts[stage];
 for(;d<v.size();d++){
  int k=v[d].k;
  C n=nml[k];auto&h=v[d].H;
  auto [a,b]=p.range(n);
  auto l=upper_bound(h.begin(),h.end(),a+tol);
  if(l==h.end()||*l>b-tol)continue;
  auto r=lower_bound(l,h.end(),b-tol);
  double t=l[(r-l)/2];
  Poly x,y;int z=p.cut(n,t,x,y);if(z<2)continue;
  int j=tree.size();tree.push_back({k,-1,-1,t});
  int i=insert(x,stage,d),m=insert(y,stage,d);
  tree[j].l=i;tree[j].r=m;return j;
 }
 cutcount[stage]++;
 if(stage==0){if(region(p.mid()))return -1;return insert(p,1);}
 if(stage==1)return insert(p,2);
 return buildAux(p,0);
}
int base;
int total[18];
vector<Tran>maps;
long long srctests=0;
void visit(const Poly&p,array<int,14> at0,int i){
 for(;i<maps.size();i++){
   auto &m=maps[i];int x=at0[i];
   while(x>=0){
    auto tr=tree[x];auto [a,b]=m.e[tr.k];
    Poly l,r;
    int t=p.cut(a,b+tr.h,l,r);srctests++;
    if(t==2){
     at0[i]=tr.l;visit(l,at0,i);
     at0[i]=tr.r;visit(r,at0,i);
     return;
    }
    x=t?tr.r:tr.l;
   }
   at0[i]=x;
 }
 int cnt=0,list[14];
 for(int j=0;j<i;j++){
  int k=-at0[j]-1;
  if(k==0)continue;
  int w=col[k][maps[j].ix];assert(w);list[cnt++]=w;
 }
 assert(cnt);total[cnt]++;mat->emit(list,cnt);
}
void addmap(C y,int i){
 C x=y-step[i];int j=c(i);int h=floor((arg(x*at(-j))-sr*.5*th)/(7*th));
 j+=7*h;
 C w=x*at(-j);int e=(i-j+56)%28+28*(i/28);
 bool rev=arg(w)>(3.5+sr*.5)*th;
 if(rev){w=conj(w)*at(sr+7);e=(sr+7-e+56)%28+28*(1-e/28);}
 assert(!c(e));
 Tran t;t.i=i;t.ix=index0[e];
 for(int k=0;k<28;k++){
   C n=rev?at(sr+7+j)*conj(nml[k]):at(j)*nml[k];
   t.e[k]={n,dot(step[i],n)};
 }
 maps.push_back(t);
}
int main(int argc,char**argv){
 string file=argv[1];double re,im;
 assert(cin>>sr>>mode>>re>>im>>m);
 r.resize(m);for(auto&t:r)assert(cin>>t);assert(cin>>L);
 D=L/cs;cy=mode==1;tr=mode/2;
 z={re,im};half=polar(1.,th*.5);
 for(int j=0;j<56;j++){u[j]=polar(1.,j*th);step[j]=(j/28?conj(z):z)*u[j];nml[j]=polar(1.,th*.5*j);}
 V levels;
 for(double a:r)levels.push_back(a),levels.push_back(-a);
 levels=uniq(levels);
 for(int k=0;k<14;k++)cuts[0].push_back({2*k,levels});
 for(int k=sr+1;k<sr+7;k++)if(k%2)cuts[0].push_back({(k+14)%28,V{0.}});
 array<V,7>S{},S1{};
 for(auto&v:S)v.push_back(0.);
 int hgroup;double hvalue;
 bool dense=true;
 while(cin>>hgroup>>hvalue){
   if(hgroup==-1){dense=false;continue;}
   if(hgroup==-2)break;
   if(dense)S[hgroup].push_back(hvalue);else S1[hgroup].push_back(hvalue);
 }
 auto sl=[](int k){return (28-k)%7;};
 for(auto&v:S)v=uniq(v);
 for(auto&v:S1)v=uniq(v);
 for(int j=0;j<14;j++){
   int k=j/2+7*(j%2);cuts[1].push_back({2*k,S[sl(k)]});
   if(!S1[sl(k)].empty())cuts[2].push_back({2*k,S1[sl(k)]});
 }
 double a,b;map<long long,Local> aux[14];
 while(cin>>hgroup>>hvalue>>a>>b){
   for(int k=0;k<14;k++)if(sl(k)==hgroup){
    auto&v=aux[k][llround(hvalue*1e8)];v.h=hvalue;v.seg.push_back({a,b});
   }
 }
 for(int k=0;k<14;k++)for(auto&v:aux[k])extra[k].push_back(v.second);
 int nn=0;for(int i=0;i<56;i++)if(!c(i))index0[i]=nn++;
 col.push_back({});
 readMode=argc>2;
 if(readMode){coef.open(argv[2]);assert(coef>>K);printf("%lld\n",K);}
 mat=new Matrix(file);
 double l=1.12*D;
 base=insert(Poly(P{0.,l*nml[sr],l*nml[sr+7]}),0);
 cerr<<"nodes "<<tree.size()<<" cells "<<nleaf<<" cols "<<mat->N<<" starts "<<cutcount[0]<<","<<cutcount[1]<<","<<cutcount[2]<<endl;
 if(readMode||getenv("SIZE")){mat->write(file);return 0;}
 l=1.1*D;
 vector<P>target{{0.,l*nml[tr],l*nml[tr+4]}};
 array<V,28>T;
 for(int k=0;k<28;k+=2){T[k]=levels;T[k].push_back(L);T[k].push_back(-L);}
 for(int i=0;i<56;i++)if(!d(i)){
   for(int j=0;j<4;j++){
    int k=(2*c(i)+sr+j*7+14)%28;
    T[k].push_back(dot(step[i],nml[k]));
   }
 }
 for(int k=0;k<28;k++)if(!T[k].empty())split(target,nml[k],uniq(T[k]));
 for(auto &p:target){
   C y=center(p);if(region(y)!=1)continue;
   maps.clear();
   for(int i=0;i<56;i++)if(!d(i))addmap(y,i);
   array<int,14>ids;ids.fill(base);
   visit(Poly(p),ids,0);
 }
 cerr<<"target "<<target.size()<<" tests "<<srctests<<" degree ";for(int a:total)cerr<<a<<",";cerr<<" rows "<<mat->M<<endl;
 mat->write(file);
}
