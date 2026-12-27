// Optional adapter for face-to-endpoint compression.
// Compile the geometry-specific emitter separately from checkpoint / extend.
// Canonical target keys and orientation signs must be supplied by the caller.
#pragma once
#include <cassert>
#include <cmath>
#include <cstdint>
#include <algorithm>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace polygon_endpoint {
using namespace std;
using Key=uint64_t;
struct Edge{int channel,variable;};        // Local channel number, global variable id (positive).
struct Image{Key key;int multiplier;};     // Include the orientation reversal and orbit multiplier.
class Equations {
 using Row=vector<int>;
 vector<Row> R;
 unordered_map<Key,int> target_rows,source_rows,vertex_rows,flags;
 vector<int> line{0,1};
 vector<double> guess{0.,1.};
 vector<double> X;
 mt19937_64 gen{2028};
 ofstream links;
 int linked=0;
 int nd,nc;
 string prefix;
 int newline(){
   int id=R.size();
   R.emplace_back();
   return id;
 }
 int lookup(unordered_map<Key,int>& table,Key t){
   auto p=table.emplace(t,-1);
   if(p.second)p.first->second=newline();
   return p.first->second;
 }
 int rootL(int i){return line[i]==i?i:line[i]=rootL(line[i]);}
 void uniteL(int i,int j){i=rootL(i);j=rootL(j);if(i!=j)line[max(i,j)]=min(i,j);}
 void term(int row,int v,int a){
   for(int k=0;k<abs(a);k++)R[row].push_back(a>0?v:-v);
 }
 Key pt(int p,int d){return Key(p)*nd+d;}
 int sr(int p,int d){return lookup(source_rows,pt(p,d));}
 int flag(int p,int d,int i,Image y){
   assert(i>=0&&i<nc);
   auto g=flags.emplace(pt(p,d)*nc+i,int(guess.size()));
   int j=g.first->second;
   if(g.second){
     line.push_back(j);
     guess.push_back(0);
     R[sr(p,d)].push_back(j);
     int k=lookup(vertex_rows,Key(p)*nc+i);
     R[k].push_back(j);
     term(lookup(target_rows,y.key),j,y.multiplier);
   }
   return j;
 }
public:
 Equations(string base,int directions,int channels):nd(directions),nc(channels),prefix(base){
   assert(nd>0&&nc>0);
   links.open(prefix+".links",ios::binary);
   assert(links);
 }
 // The vector argument has an unused entry 0 and one entry per chamber variable.
 void set_guess(vector<double> x){X=std::move(x);}
 void read_guess(string compressed,string binary_estimate){
   ifstream inp(compressed,ios::binary);int h[3];inp.read((char*)h,12);assert(inp);
   vector<int> repr(h[2]+1);
   inp.read((char*)repr.data(),4*repr.size());assert(inp);
   vector<double> estimate(h[1]+2,.5);estimate.back()=0.;
   ifstream ini(binary_estimate,ios::binary);ini.read((char*)(estimate.data()+1),8*h[1]);assert(ini);
   X.resize(h[2]+1);
   for(int j=1;j<=h[2];j++)X[j]=repr[j]>=0?estimate.at(repr[j]):1-estimate.at(-repr[j]);
 }
 // Each source cell has CCW sides. A shared side occurs twice, oppositely oriented.
 // point numbers p,q are local; d is an unoriented parallel class.
 // orbit(p,d,channel) converts a translated endpoint to a target Image.
 template<class Edges,class Canonical>
 void segment(int p,int q,int d,const Edges& terms,Canonical orbit){
   assert(p>=0&&q>=0&&p!=q&&d>=0&&d<nd);
   int l=sr(p,d),r=sr(q,d);
   R[l].push_back(-1);R[r].push_back(1);
   for(Edge e:terms)if(e.variable){
      int i=e.channel,u=e.variable;assert(u>0&&u<X.size());
      int a=flag(p,d,i,orbit(p,d,i)),b=flag(q,d,i,orbit(q,d,i));
      guess[a]+=X[u];guess[b]-=X[u];
      uniteL(a,b);
      int t[3]={a,b,u};links.write((char*)t,sizeof t);linked++;
   }
 }
 // Start a separate fundamental polygon or layer. Its point ids may restart at zero.
 void next_patch(){
   source_rows.clear();vertex_rows.clear();flags.clear();
 }
 void target(Key key,int weight){term(lookup(target_rows,key),1,-weight);}
 struct Dsu{
   int n,delta;
   vector<int> p;
   explicit Dsu(int m):n(m),delta(0),p(m){iota(p.begin(),p.end(),0);}
   int find(int x){if(x<0)return -find(-x);return p[x]==x?x:p[x]=find(p[x]);}
   void unite(int x,int y){
     int a=find(x),b=find(y);
     if(a==b)return;
     if(abs(a)<abs(b))swap(a,b);
     if(a==-b)b=0;
     assert(abs(a)>1);
     if(a<0)a=-a,b=-b;
     p[a]=b;delta++;
   }
 };
 void write(){
   const auto& base=prefix;
   links.close();assert(links);
   int nf=guess.size();
   vector<int> l(nf,-1);
   for(int j=2;j<nf;j++){
     int i=rootL(j);
     if(l[i]<0)l[i]=newline();
     R[l[i]].push_back(j);
   }
   next_patch();target_rows.clear();
   cerr<<"flags "<<nf<<" constraints "<<R.size()<<" links "<<linked<<endl;
   vector<Key> tags(nf);
   for(auto& h:tags)h=gen();
   Dsu p(nf);
   for(int t=0;;t++){
     int total=0;
     p.delta=0;
     unordered_set<Key> seen;
     bool dupe=t%3==0&&t>0;
     for(int j=0;j<R.size();j++){
       auto&r=R[j];int w=0;
       for(int i:r){
         int x=p.find(i);if(!x)continue;
         int k=0;
         while(k<w&&r[k]!=-x)++k;
         if(k<w)r[k]=r[--w];
         else r[w++]=x;
       }
       if(!w)continue;
       if(w==1){p.unite(r[0],0);continue;}
       if(w==2){p.unite(r[0],-r[1]);continue;}
       if(dupe){
         Key h=0;for(int k=0;k<w;k++)h+=r[k]>0?tags[r[k]]:-tags[-r[k]];
         if(!seen.insert(min(h,-h)).second)continue;
       }
       r.resize(w);
       if(total!=j)swap(R[total],R[j]);
       ++total;
     }
     R.resize(total);
     cerr<<"pass "<<t<<" rows "<<total<<" merge "<<p.delta<<endl;
     if(!p.delta&&dupe)break;
   }
   vector<int> label(nf),rep(nf);
   int n=0;
   for(int i=2;i<nf;i++){
     int x=abs(p.find(i));if(x>1&&!label[x])label[x]=++n;
   }
   label[1]=n+1;
   vector<double> sums(n+2);
   vector<int> cnt(n+2);
   for(int i=1;i<nf;i++){
     int x=p.find(i),k=label[abs(x)];
     rep[i]=x>0?k:-k;
     sums[k]+=x>0?guess[i]:-guess[i];
     cnt[k]++;
   }
   ofstream out(base+".fg",ios::binary);
   int header[]={int(R.size()),n,nf-1};
   out.write((char*)header,12);
   out.write((char*)rep.data(),sizeof(int)*nf);
   int nz=0;
   for(int j=0;j<R.size();j++){
     for(int u:R[j]){
       int v=u>0?rep[u]:-rep[-u];
       assert(v);
       int dat[]={j,abs(v)==n+1?0:abs(v),(v>0?1:-1)*(abs(v)==n+1?2:1)};
       out.write((char*)dat,sizeof dat);nz++;
     }
   }
   ofstream f(base+".fg.sol");f<<setprecision(17);
   for(int i=1;i<=n;i++)f<<sums[i]/max(1,cnt[i])<<'\n';
   cerr<<"done "<<R.size()<<" x "<<n<<" nz "<<nz<<endl;
 }
};
} // namespace polygon_endpoint
