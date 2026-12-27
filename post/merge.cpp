// Compress equations sum(row) = 1 by coalescing equal variables,
// pairs summing to 1, and variable differences along adjacent chambers.
#include <vector>
#include <array>
#include <algorithm>
#include <cstdio>
#include <random>
#include <cassert>
#include <unordered_map>
#include <fstream>
#include <iostream>
using namespace std;
struct DS{
 vector<int> p;
 vector<uint64_t> tags;
 int delta=0;
 DS(int n):p(n+1),tags(2*n+1){
  mt19937_64 gen(0x73875826);
  for(int k=0;k<=n;k++)p[k]=k;
  for(auto& h:tags)h=gen();
 }
 int seek(int k){
   if(k<0)return -seek(-k);
   int r=p[k];return r==k?k:p[k]=seek(r);
 }
 void join(int a,int b){
   a=seek(a);b=seek(b);
   if(a==b)return;
   if(abs(b)>abs(a))swap(a,b);
   if(a==-b)b=0;
   if(a<0)a=-a,b=-b;
   p[a]=b;delta++;
 }
 uint64_t tag(int a){return tags[a+int(p.size())-1];}
};
struct Elem{int i,j,val;};
struct Row{int start,n;};
int main(int argc,char** argv){
 if(argc<3)return 2;
 ifstream data(argv[1],ios::binary);int M,N;
 data.read((char*)&M,4);data.read((char*)&N,4);assert(data.good());
 DS d(N);vector<vector<int>> raw(M);
 Elem t;
 while(data.read((char*)&t,sizeof t))if(t.j!=0)raw[t.i].push_back(t.j);
 vector<Row> rows;vector<int>a;
 for(auto&r:raw){
   if(r.size()==2)d.join(r[0],-r[1]);
   else{
     if(r.size()<2){cerr<<"degree "<<r.size()<<endl;return 3;}
     rows.push_back({int(a.size()),int(r.size())});
     for(int j:r)a.push_back(j);
   }
 }
 raw.clear();raw.shrink_to_fit();
 cerr<<M<<" x "<<N<<" initial eqs "<<rows.size()<<" dsu "<<d.delta<<"\n";
 for(int it=0;it<40;it++){
   d.delta=0;
   unordered_map<uint64_t,int> single;single.reserve(rows.size()*3);
   vector<Row> keep;
   vector<int>copy;
   for(auto r:rows){
     int pos=r.start,k=r.n;int* w=a.data()+pos;
     uint64_t h=0;
     for(int j=0;j<k;j++)w[j]=d.seek(w[j]),h+=d.tag(w[j]);
     auto seen=single.emplace(h,INT32_MIN);
     if(!seen.second){
       if(seen.first->second!=INT32_MIN){cerr<<"zero diff "<<it<<"\n";return 5;}
       continue;
     }
     keep.push_back(r);
     for(int j=0;j<k;j++){
       uint64_t key=h-d.tag(w[j]);
       auto res=single.emplace(key,w[j]);
       if(!res.second){
          if(res.first->second==INT32_MIN){cerr<<"zero diff "<<it<<"\n";return 5;}
          d.join(w[j],res.first->second);
       }
       for(int z=0;z<j;z++)if(w[j]==-w[z]){cerr<<"zero pair "<<it<<" "<<r.start<<" "<<w[j]<<"\n";return 4;}
     }
   }
   rows.swap(keep);
   cerr<<"iter "<<it<<" rows "<<rows.size()<<" merged "<<d.delta<<endl;
   if(!d.delta)break;
 }
 vector<int> name(N+1),repr(N+1);int n=0;
 for(int k=1;k<=N;k++){
   int i=d.seek(k);
   if(i&&!name[abs(i)])name[abs(i)]=++n;
   repr[k]=i<0?-name[-i]:name[i];
 }
 cerr<<"reduced "<<rows.size()<<" x "<<n<<"\n";
 ofstream out(argv[2],ios::binary);
 int dims[]={int(rows.size()),n,N};
 out.write((char*)dims,sizeof dims);
 out.write((char*)repr.data(),(N+1)*sizeof(int));
 int m=0;
 for(auto r:rows){
   int b=2;
   for(int j=r.start;j<r.start+r.n;j++){
     int x=repr[abs(a[j])];if(a[j]<0)x=-x;
     if(!x)b--;
     else{
       Elem e={m,abs(x),x>0?1:-1};out.write((char*)&e,sizeof e);
       if(x<0)b-=2;
     }
   }
   if(b){Elem e={m,0,-b};out.write((char*)&e,sizeof e);}
   m++;
 }
}
