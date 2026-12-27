#include "porbq.cpp"
#include "cadical.hpp"
#include <iostream>
#include <map>
struct TestSAT:Test{
 using Test::Test;
 struct Node{int site,depth;};
 bool solve(Pt x,int root,int depth,int*out,int limit,int nt,int seed,int maxrows){
    if(!ok(x))return false;
    ids.clear();pts.clear();idx(x,root,-1,-1);
    if(__builtin_popcount(pts[0].m)>nt)return false;
    vector<Node> rows={{0,0}};
    if(seed){
       for(int i=1;i<n;++i){
          Pt u=q+(x-q)*R[i];
          if(!ok(u))continue;
          int t=idx(u,(root+i)%n,0,i+11);
          rows.push_back({t,0});
       }
    }
    struct Rec{array<int,3> t;int at;};
    vector<Rec> cs;
    for(int k=0;k<(int)rows.size();++k){
       auto [site,d]=rows[k];
       if((int)rows.size()>maxrows)return false;
       for(int m=pts[site].m;m;m&=m-1){
           int role=__builtin_ctz(m);
           int high=pts.size();
           int a=nb(site,role*2),b=nb(site,role*2+1);
           if(d<depth)for(int j=high;j<(int)pts.size();++j)rows.push_back({j,d+1});
           if(site<=a&&site<=b)cs.push_back({{site,a,b},0});
       }
    }
    vector<vector<int>> occ(pts.size());
    CaDiCaL::Solver sl;
    sl.set("quiet",1);
    int ix=rows.size();
    for(auto& c:cs){
       c.at=++ix;
       for(int j:c.t){
          for(int z:occ[j])sl.clause(-z,-ix);
          occ[j].push_back(ix);
       }
    }
    vector<int> assumptions;
    for(int i=0;i<(int)rows.size();++i){
       for(int k:occ[rows[i].site]) sl.add(k);
       sl.add(-i-1);sl.add(0);
       assumptions.push_back(i+1);
    }
    for(int tries=0;tries<4;tries++){
        for(int a:assumptions)sl.assume(a);
        sl.limit("conflicts",limit);
        if(sl.solve()!=20)return false;
        vector<int> next;
        for(int a:assumptions)if(sl.failed(a))next.push_back(a);
        if(next.size()==assumptions.size())break;
        assumptions.swap(next);
    }
    if(assumptions.size()>150)return false;
    int*p=out+1;
    out[0]=assumptions.size();
    for(int a:assumptions){
       vector<int> rec;
       for(int j=rows[a-1].site;j;j=pts[j].from)rec.push_back(pts[j].step);
       if(p-out+rec.size()>7700)return false;
       *p++=rec.size();
       for(auto it=rec.rbegin();it!=rec.rend();++it)*p++=*it;
    }
    return true;
 }
 int sample(int d1,int d2,int*out,int depth,int limit,int nt,int max,int pick,int seed,int maxrows){
    int count=0;
    for(int d=d1;d<=d2;++d)for(int v=0;v<=(abs(pick)==1?4*d:0);v++)for(int u=0;u<=(abs(pick)==2?n*d:0);u++){
       if(gcd(gcd(u,d),v)!=1)continue;
       Pt offset=(double(u)*((pick<0?conj(root):root)-1.)-double(v))*(imag(q)*2*imag(root)/d);
       for(int j=0;j<=n/2;j++){
          int*dst=out+count*8000;
          Pt x=R[j]*(1.-1e-7+offset);
          if(!solve(x,j,depth,dst+4,limit,nt,seed,maxrows))continue;
          dst[0]=d;dst[1]=u;dst[2]=j;dst[3]=v;
          if(++count>=max)return count;
       }
    }
    return count;
 }
};
extern "C" int search_cad(int n,int a,int b,double x,double y,int n1,int n2,int*out,int depth,int lim,int nt,int max,int pick,int seed,int maxrows){
 TestSAT s(n,a,b,x,y);
 return s.sample(n1,n2,out,depth,lim,nt,max,pick,seed,maxrows);
}
