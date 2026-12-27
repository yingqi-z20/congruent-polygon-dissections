#include "pivot.hpp"
int main(int argc,char**argv){
 try{
  if(argc<4)return 2;
  Save f;f.loadbin(argv[1]);f.counts();
  for(int t=4;t<argc;t++){
   int k=atoi(argv[t]);if(k==-1)f.minimize();else if(k==-2)f.prune();else if(k<=0)f.basis(-k);
   else {
     ll B=f.B;
     bool done=f.pass(k);
     if(f.B!=B)for(auto &x:f.bias)x*=f.B/B;
     if(done){f.finishflags(argv[2]);return 0;}
     else f.counts();
   }
  }
  string base=argv[3];
  vector<int> cols,idx(f.N+1);
  for(int j=1;j<=f.N;j++)if(f.C[j].size())idx[j]=cols.size(),cols.push_back(j);
  if(getenv("SOL")){
    ifstream in(base+".sol");ll mul;in>>mul;assert(in&&mul>=1);
    f.B=safe((ll2)mul*f.B);for(auto&r:f.R)r.b=safe((ll2)r.b*mul);
    for(auto&x:f.X)x=safe((ll2)x*mul);for(auto&x:f.bias)x=safe((ll2)x*mul);
    f.dx.assign(f.N+1,0);for(int j:cols)in>>f.dx[j];assert(in);
    for(auto&r:f.R)if(r.pivot<0){
      ll2 t=r.b;for(auto e:r.v)t-=(ll2)e.x*f.dx[e.j];assert(t==0);
    }
    f.finishflags(argv[2]);return 0;
  }
  ofstream out(base);
  for(auto&r:f.R)if(r.pivot<0){
    vector<ll> v(cols.size());for(auto e:r.v)v[idx[e.j]]=e.x;
    for(auto z:v)out<<z<<" ";out<<r.b<<"\n";
  }
 }catch(runtime_error&e){cerr<<"fail "<<e.what()<<endl;return 1;}
}
