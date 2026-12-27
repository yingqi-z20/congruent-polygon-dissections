#define LIB40
#include "degree40.cpp"
#include <unordered_set>
struct Plan:Model{
 bool close(Z z,int g)const{
   double t=px(z);double e=1e-7;
   if(g<p)return (t<ra+e&&t>rb-e&&(t>rhi-e||t<rlo+e))||(rc>0&&t<rc+e);
   if(pp(z*targetFactor[g-p])>R+e)return false;
   return t>ra-e||(t>rc-e&&t<rb+e)||(t>rlo-e&&t<rhi+e);
 }
 struct Node{Z z;int g,root,par,e,depth;};
 vector<Node>n;
 vector<int>sign;
 vector<int>uf,def;
 unordered_map<Key,int,Hash>a;
 vector<string>name;
 int root(int x){return x==uf[x]?x:uf[x]=root(uf[x]);}
 vector<int> route(int j){
  vector<int>r;
  while(n[j].par>=0){r.push_back(n[j].e);j=n[j].par;}
  reverse(r.begin(),r.end());return r;
 }
 int add0(Z z,int g,int v,string s){
   int id=n.size();n.push_back({z,g,id,-1,-1,0});
   sign.push_back(v);name.push_back(s);uf.push_back(id);def.push_back(v);
   a.emplace(Key{int(lround(z.real()*1e8)),int(lround(z.imag()*1e8)),g},id);
   return id;
 }
 int gen(int i){
   int g=p+(5-i)%5; double d=cosp*R;
   for(int s:{-1,1})for(int t:{-1,1})add0(d*Z(s,t*tan(pi/8)),g,s*t,"P"+to_string(s)+"."+to_string(t));
   for(int l=0;l<p+q;l++){
      auto f=[&](double r,int u,string c){
        if(r<=0)return;
        for(int s:{-1,1})for(int t:{-1,1})add0(r*Z(s,t*tan(pi/40)),l,-s*t*u,c+to_string(l)+"."+to_string(s)+"."+to_string(t));
      };
      f(ra,1,"A");f(rb,-1,"B");f(rc,1,"C");f(rlo,1,"G");f(rhi,-1,"H");
   }
   return n.size();
 }
 int run(int i,int dep,int detail){
   a.clear();n.clear();sign.clear();uf.clear();name.clear();def.clear();
   int k=gen(i),L=k,in=k,step=0;
   for(int j=0;j<n.size()&&L;j++){
     auto v=n[j];if(v.depth>=dep)break;
     for(int t:groups[v.g]){
       if(v.e==t)continue;
       Z z=v.g<p?v.z+dirs[t]:v.z-dirs[t];int g=v.g<p?end[t]:hue[t];
       if(!close(z,g))continue;
       auto e=a.emplace(Key{int(lround(z.real()*1e8)),int(lround(z.imag()*1e8)),g},n.size());
       if(e.second){n.push_back({z,g,v.root,j,t,v.depth+1});continue;}
       int o=e.first->second;auto w=n[o];
       int x=root(v.root),y=root(w.root);if(x==y)continue;
       step=1+v.depth+w.depth;
       if(detail){
         cout<<step<<" "<<name[v.root]<<" ("<<def[x]<<") -> "<<name[w.root]<<" ("<<def[y]<<") :";
         for(int k:route(j))cout<<" "<<k;
         cout<<" "<<t;auto h=route(o);reverse(h.begin(),h.end());for(int k:h)cout<<" "<<k;cout<<endl;
       }
       L-=(def[x]!=0)+(def[y]!=0);uf[y]=x;def[x]+=def[y];L+=(def[x]!=0);
     }
     if(v.depth>n[j-1+(j==0)].depth&&detail)cerr<<"dep="<<v.depth<<" left="<<L<<" visited="<<j<<" of "<<n.size()<<endl;
     if(n.size()>5000000)break;
   }
   if(detail){for(int j=0;j<k;j++)if(def[root(j)])cout<<name[j]<<" = "<<root(j)<<endl;}
   return L?L:-step;
 }
};
int main(int argc,char**argv){
 string line;
 int dep=atoi(argv[1]),detail=argc>2;
 int cnt=0;
 while(getline(cin,line)){
   double a,b,c,d,s,h;int i;
   istringstream o(line);o>>i>>d>>a>>b>>c>>s>>h;Plan M;setup(M,d,a,b,c,s,h,i);cnt++;
   int u=M.run(i,dep,detail);cout<<cnt<<" "<<u<<" "<<M.n.size()<<endl;
 }
}
