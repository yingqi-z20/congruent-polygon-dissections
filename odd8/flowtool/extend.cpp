#include "rescue.hpp"
using W=uint64_t;
struct Basis{
 int m,s,d;
 vector<int> q;
 vector<W> rows;
 Basis(int m):m(m),s((m+63)/64),d(2*s),q(m),rows(m*d){}
 W* at(int i){return rows.data()+i*d;}
 static void add(W*u,const W*v,int sign,int s){
  if(!sign)return;
  int k=sign==1?0:s;
  for(int i=0;i<s;i++){
   W a=u[i],b=u[i+s],c=v[i+k],d=v[i+s-k];
   W x=~(a|b),y=~(c|d);
   u[i]=(a&y)|(x&c)|(b&d);
   u[i+s]=(b&y)|(x&d)|(a&c);
  }
 }
 void add(W*u,const W*v,int sign){add(u,v,sign,s);}
 static int mod(ll x){return (x%3+4)%3-1;}
 int get(W*u,int i){return int(u[i/64]>>(i%64)&1)-int(u[i/64+s]>>(i%64)&1);}
 void put(W*u,int i,int sign){if(sign)u[i/64+(sign==1?0:s)]|=1ull<<(i%64);}
 bool insert(W* u,int j){
   for(int p=0;p<s;){
     W b=u[p]|u[p+s];if(!b){++p;continue;}
     int i=p*64+__builtin_ctzll(b);
     if(q[i])add(u,at(i),-get(u,i));
     else{q[i]=j;add(at(i),u,get(u,i));return true;}
   }
   return false;
 }
};
struct Extend:Rescue{
 void prepare(int copies){
   sync();
   vector<int> ids,ind(M,-1),col,pack(N+1,-1);
   vector<vector<Entry>> V;
   for(int i=0;i<M;i++)if(R[i].pivot==-1)ind[i]=ids.size(),ids.push_back(i);
   for(int j=1;j<=N;j++)if(C[j].size())col.push_back(j);
   sort(col.begin(),col.end(),[&](int a,int b){return C[a].size()<C[b].size();});
   for(int j:col)pack[j]=V.size(),V.emplace_back();
   for(int i:ids)for(auto e:R[i].v)V[pack[e.j]].push_back({ind[i],e.x});
   int m=ids.size();Basis A(m);vector<W> tmp(A.d);
   int rank=0;
   for(int j:col){
     fill(tmp.begin(),tmp.end(),0);
     for(auto e:V[pack[j]])A.put(tmp.data(),e.j,A.mod(e.x));
     rank+=A.insert(tmp.data(),j);
   }
   fill(tmp.begin(),tmp.end(),0);
   for(int i=0;i<m;i++)A.put(tmp.data(),i,A.mod(R[ids[i]].b));
   cerr<<"rank "<<rank<<" / "<<m<<" rhs extra "<<A.insert(tmp.data(),-1)<<endl;
   for(int i=0;i<m;i++)if(A.q[i]==-1){A.q[i]=0;fill(A.at(i),A.at(i)+A.d,0);}
   int c=m-rank;
   Basis B(c);int d=B.d;
   if(!c)return;
   int n0=0;
   for(int i=0;i<M;i++)if(children[i].size()||hidden[i].size()||ind[i]>=0)ind[i]=n0++;
   vector<W> code(d*n0);
   auto w=[&](int i){assert(ind[i]>=0);return code.data()+ind[i]*d;};
   int free=0;
   for(int i=m-1;i>=0;i--){
     W*u=w(ids[i]);
     if(!A.q[i])B.put(u,free++,1);
     else{
       W*a=A.at(i);assert(A.get(a,i)==1);
       for(int j=i+1;j<m;j++)if(int z=A.get(a,j))B.add(u,w(ids[j]),-z);
     }
   }
   assert(free==c);
   for(int i=order.size()-1;i>=0;i--){
     int a=order[i];if(children[a].empty())continue;
     assert(B.mod(divs[a]));
     for(auto e:children[a])if(ind[e.j]>=0){
       int y=B.mod(e.x)*B.mod(divs[a]);
       if(y)B.add(w(a),w(e.j),-y);
     }
   }
   vector<int> dormant,use;
   vector<char> fixed(N+1);
   vector<W> D(d);
   for(int j=1;j<=N;j++)if(from[j])dormant.push_back(j);
   mt19937_64 gen(49271);
   for(int l=0;l<copies;l++){
     if(l)B=Basis(c);
     int delta=0,active=0;
     vector<double> priority(N+1);
     for(int j:dormant)priority[j]=bycol[j].size()*(1+.4*double(gen()>>11)*0x1p-53);
     sort(dormant.begin(),dormant.end(),[&](int a,int b){return priority[a]<priority[b];});
     for(int j:dormant)if(!fixed[j]){
       fill(D.begin(),D.end(),0);
       for(auto e:bycol[j])if(int h=B.mod(e.x))B.add(D.data(),w(e.j),h);
       if(any_of(D.begin(),D.end(),[](W x){return x!=0;})){
         active++;
         if(B.insert(D.data(),j)){use.push_back(j);fixed[j]=1;delta++;}
       }
     }
     cerr<<"pass "<<l<<" active "<<active<<" added rank "<<delta<<endl;
     if(!delta)break;
   }
   for(int j:use)inject(j);
   stats();
 }
};
int main(int argc,char**argv){
 try{
   if(argc<4||(argc-4)%4)return 2;
   Extend f;f.loadbin(argv[1]);f.init();
   for(int t=4;t+3<argc;t+=4){
     f.park(atoi(argv[t]),atoi(argv[t+1]),atoi(argv[t+2]));
     f.costcap=atoi(argv[t+3]);f.run();
     f.rescue();if(!f.stats()){f.back(string(argv[2])+".done");return 0;}
   }
   f.prepare(atoi(argv[3]));f.serialize(argv[2]);
 }catch(runtime_error&e){cerr<<"fail "<<e.what()<<endl;return 1;}
}
