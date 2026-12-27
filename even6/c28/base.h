// Numerical construction of the 28-to-22 D4+D7/C14 matrix; run only as a candidate search.
#include <algorithm>
#include <array>
#include <cassert>
#include <complex>
#include <fstream>
#include <iostream>
#include <cmath>
#include <vector>
#include <unordered_map>
#include <unordered_set>
#include <numeric>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <set>
#include <string>
using namespace std;
using C=complex<double>;using V=vector<double>;using P=vector<C>;
const double pi=acos(-1.),th=pi/14,tol=2e-9;
const C J(0,1);
C u[60];
C at(int j){return u[(j+56)%28];}
double dot(C a,C b){return real(conj(a)*b);}
V uniq(V t){
 sort(t.begin(),t.end());
 t.erase(unique(t.begin(),t.end(),[](double a,double b){return b-a<tol;}),t.end());
 return t;
}
C center(const P& p){C s=0;for(auto z:p)s+=z;return s/(double)p.size();}
void split(vector<P>&cells,C n,const V&heights){
  vector<P> out;
  out.reserve(cells.size()+280);
  for(auto&p:cells){
    double lo=1e6,hi=-1e6;
    for(C x:p){double t=dot(n,x);lo=min(lo,t);hi=max(hi,t);}
    for(auto it=upper_bound(heights.begin(),heights.end(),lo+tol);it!=heights.end()&&*it<hi-tol;it++){
      P low,high;C a=p.back();double d=dot(n,a)-*it;
      for(C b:p){
        double e=dot(n,b)-*it;
        if(abs(d)>tol&&abs(e)>tol&&(d>0)!=(e>0)){
          C x=a+(b-a)*d/(d-e);low.push_back(x);high.push_back(x);
        }
        if(e<=tol)low.push_back(b);
        if(e>=-tol)high.push_back(b);
        a=b;d=e;
      }
      assert(low.size()>=3&&high.size()>=3);
      out.push_back(std::move(low));p=std::move(high);
    }
    out.push_back(std::move(p));
  }
  cells.swap(out);
}
struct Key{long long x,y;int d;bool operator==(const Key&o)const{return d==o.d&&x==o.x&&y==o.y;}};
struct Hash{size_t operator()(Key k)const{return 74602789ull*k.x+415379ull*k.y+k.d;}};
struct Entry{int i,j,val;};
struct Matrix{
 int M=0,N=0,j=0;int w[24];
 FILE*f;
 Matrix(const string&name){f=fopen(name.c_str(),"wb");assert(f);fwrite(w,4,2,f);}
 void emit(int*a,int n){fwrite(&n,4,1,f);fwrite(a,4,n,f);M++;}
 void write(const string&name){fseek(f,0,SEEK_SET);fwrite(&M,4,1,f);fwrite(&N,4,1,f);fclose(f);}
};
C z,step[56],half;


double L,D,cs=cos(th*.5);
int sr,cy,tr,mode,m;
V r;
int region(C x){
 double h=abs(x)*cos(remainder(arg(x),th));
 if(h>L)return 2;
 for(int j=m-1;j>=0;j--)if(h>r[j])return (m-j)%2;
 return (m+1)%2;
}
int c(int i){return (i-(i/28)*sr)%7;}
int d(int i){return cy?i%2+2*(i/28):(i-(i/28)*tr)%4;}
