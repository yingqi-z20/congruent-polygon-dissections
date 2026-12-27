// Accelerated projected dual, candidate finder only. Exact verification is independent.
#include <vector>
#include <cmath>
#include <iostream>
#include <fstream>
#include <algorithm>
#include <numeric>
#include <cstdlib>
#include <chrono>
using namespace std;
using d=double;
using vec=vector<d>;
struct Row{int i,j;d b,w;};
struct E{int i,j,x;};
struct Solver{
 int n,m,N;
 vector<Row>a;
 vector<int> col;
 vector<int> ptr,row;
 vector<d> wt;
 void load(const char*path){
   ifstream f(path,ios::binary);
   int k[3];f.read((char*)k,12);
   m=k[0];n=k[1];N=k[2];
   f.seekg(12+4*(long long)(N+1));
   a.resize(m);ptr.assign(n+2,0);wt.assign(n+1,0);
   for(auto&r:a)r=Row{-1,-1,0.,0.};
   E e;
   while(f.read((char*)&e,sizeof(e))){
     auto&r=a[e.i];
     if(e.j==0){r.b-=.5*e.x;continue;}
     if(r.i<0)r.i=col.size();
     for(int z=0;z<abs(e.x);z++){
       col.push_back(e.x>0?e.j:-e.j);
       ptr[e.j+1]++;
       wt[e.j]++;
     }
     r.j=col.size();
   }
   for(auto&r:a){
    int size=r.j-r.i;
    r.w=size?1./size:0;
   }
   for(int j=1;j<=n;j++)if(wt[j])wt[j]=1./wt[j];
   partial_sum(ptr.begin(),ptr.end(),ptr.begin());
   row.resize(col.size());
   auto p=ptr;
   for(int i=0;i<m;i++){
     auto&r=a[i];
     for(int j=r.i;j<r.j;j++){
       int v=col[j];
       row[p[abs(v)]++]=v>0?i+1:-i-1;
     }
   }
   cerr<<m<<" x "<<n<<" entries "<<col.size()<<endl;
 }
 d dot(const vec&v,const vec&w){
   d s=0;for(size_t j=0;j<v.size();j++)s+=v[j]*w[j];return s;
 }
 void save(const vec&x,const char*path){
  ofstream f(path,ios::binary);
  f.write((const char*)&x[1],sizeof(d)*n);
 }
 void dual(int steps,d margin,d start,const char*path, int freq){
   vec x(n+1,start),y(m+1),z(m+1);
   auto t0=chrono::steady_clock::now();
   for(int k=1;k<=steps;k++){
     double dual=0;
     int small=0;
     for(int j=1;j<=n;j++){
       d t=0;
       for(int i=ptr[j];i<ptr[j+1];i++){
         int q=row[i];t+=q>0?y[q]:-y[-q];
       }
       x[j]=clamp(start+t*wt[j],margin,1-margin);
       if(x[j]==margin||x[j]==1-margin)++small;
       dual-=.5*t+(.5-margin)*abs(t);
     }
     double norm=0,mx=0;
     d w=(d)(k-1)/(k+2);
     for(int i=0;i<m;i++){
       auto r=a[i];
       d b=r.b;
       for(int j=r.i;j<r.j;j++){
         int q=col[j];b-=q>0?x[q]:-x[-q];
       }
       norm+=b*b;mx=max(mx,abs(b));
       dual+=r.b*y[i+1];
       d h=y[i+1]+r.w*b;
       y[i+1]=h+w*(h-z[i+1]);z[i+1]=h;
     }
     if(k%freq==0||k==steps){
       cerr<<k<<" norm "<<sqrt(norm)<<" max "<<mx<<" clipped "<<small<<" gap "<<dual<<" s "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;
       save(x,path);
       if(dual>1e-6)break;
     }
   }
 }
};
int main(int argc,char**argv){
 Solver s;
 s.load(argv[1]);s.dual(atoi(argv[3]),atof(argv[4]),atof(argv[5]),argv[2],atoi(argv[6]));
}
