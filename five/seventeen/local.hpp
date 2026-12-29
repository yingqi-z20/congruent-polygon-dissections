#pragma once
// 由 ../mixed/local.hpp 改写，DIRECT 表示三份同向。
#ifndef DIRECT
#define DIRECT 0
#endif
// 格点 (i,j) 标记整周中的 ix+jy。只要求半径 r 内填写完整轨道等式。
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <stdexcept>
#include <vector>
#include <map>
#include <functional>
using namespace std;
inline void ck(bool t){if(!t)throw logic_error("inconsistent");}
// The textual replay format uses %lld on both Darwin and Linux.
using I=long long;
static_assert(sizeof(I)==8);
struct Local{
   using Pos=pair<int,int>;
   map<Pos,int> id;
   vector<Pos> xy;
   int n,mid=0,cn;
   using Trip=array<int,3>;
   vector<Trip> cols,rows;
   vector<int> use,sol;
   int visits=0,maxsteps=5000;
   static int norm(int i,int j){return max({abs(i),abs(j),abs(i+j)});}
   struct Fold{
      int a=0,b=0,h=0;
      Pos key(int i,int j)const{
         if(h){
            I k=I(a)*i+I(b)*j;return {int((k%h+h)%h),0};
         }
         if(a||b){
            int z=a?i:j,t=a?a:b;
            ck(t>0);int k=(z-(z%t+t)%t)/t;
            return {i-k*a,j-k*b};
         }
         return {i,j};
      }
   } fold;
   int loc(int i,int j){return id.at(fold.key(i,j));}
   Local(int r,Fold f):fold(f){
      ck(r>0&&r<=100);
      for(int d=0;d<=r+2;d++){
         for(int i=-d;i<=d;i++)for(int j=-d;j<=d;j++)if(norm(i,j)==d){
            auto k=fold.key(i,j);if(!id.count(k)){id[k]=xy.size();xy.emplace_back(i,j);}
         }
         if(d==r)mid=2*xy.size();
         if(d==r+1)cn=2*xy.size();
      }
      n=2*xy.size();use.resize(cn);
      rows.resize(mid,{-1,-1,-1});
      for(int u=0;u<cn;u++){
         auto [i,j]=xy[u/2];int k=u%2,s=(k?-1:1);
         Trip t={2*loc(i+s,j)+k,2*loc(i,j+s)+k,DIRECT ? u : (u^1)};
         ck(t[0]!=t[1]&&t[0]/2!=t[2]/2&&t[1]/2!=t[2]/2);
         for(int l=0;l<3;l++)if(t[l]<mid){
            ck(rows[t[l]][l]==-1);
            rows[t[l]][l]=u;
         }
         cols.push_back(t);
      }
      for(auto t:rows)for(int j:t)ck(j>=0);
   }
};
