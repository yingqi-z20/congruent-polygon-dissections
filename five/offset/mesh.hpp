// 只为试探选路径。取整后的点和掩码不参与证明。
struct Mesh{
   Tree& t;
   int N,L,K,size;
   struct Step{
      unsigned char out[15];
   };
   struct Cell{
      int child[15];
      unsigned char p[3];
   };
   vector<vector<Step>> layer;
   vector<Cell> cells;
#ifdef OFFSET_MEMO
#include "memo.hpp"
#endif
   int tested=0,level=0,num=0;
   Mesh(Tree& t):t(t){}
   C pos(int id)const{
      ck(id>=1);
      --id;return {double(id%L-K)/N,double(id/L-K)/N};
   }
   int nearest(C v)const{
      int i=int(nearbyint(N*real(v)))+K,j=int(nearbyint(N*imag(v)))+K;
      if(i<0||j<0||i>=L||j>=L)return 0;
      return 1+j*L+i;
   }
   Mask base(int id,int back,int dep){
      Mask a;
      if(!id){for(int&x:a.p)x=0;return a;}
      Cell& c=cells[id];
      for(int j=0;j<3;j++)a.p[j]=c.p[j];
      if(dep)for(int j=0;j<15;j++)if(j!=back)a.a[j]=layer[dep-1][c.child[j]].out[j];
      return a;
   }
   int extract(int id,int back,int dep,C z,Word w){
      Mask a=base(id,back,dep);
      int val=t.infer(a,back);
      for(int i=0;i<15;i++)if(a.a[i]!=Tree::full(i)){
         int v=a.a[i];a.a[i]=Tree::full(i);
         if(t.infer(a,back)==val)continue;
         a.a[i]=v;
         ck(dep>0&&id);
         int q=extract(cells[id].child[i],Tree::flip(i),dep-1,t.next(z,i),16*w+i+1);
         ck(q==v);
      }
      for(int k=0;k<3;k++){
         int v=a.p[k];if(v==2)continue;
         a.p[k]=2;
         if(t.infer(a,back)==val)continue;
         a.p[k]=v;
         int l=-1;
         if(!v)t.g.top(t.g.c+t.g.eta[2*k]*z,l);
         t.obs.push_back({w,k,v,max(0,l)});
      }
      return val;
   }
   template<class F> bool go(int scale,int maxlevel,double margin,int limit,F callback){
      ck(maxlevel<=DEG);
      N=scale;K=int(ceil((1+abs(t.g.c)+.005)*N));L=2*K+1;
      size=1+L*L;
      cells.resize(size);
      t.eps=margin;
      for(int i=1;i<size;i++){
         C z=pos(i);Cell& c=cells[i];
         for(int j=0;j<3;j++)c.p[j]=t.where(z,j);
         for(int j=0;j<15;j++)c.child[j]=nearest(t.next(z,j));
      }
#ifdef OFFSET_MEMO
      cache.assign(1<<14,Memo{});
#endif
      tested=0;layer.clear();layer.resize(maxlevel+1);
      for(int d=0;d<=maxlevel;d++){
         level=d;
         auto& a=layer[d];
         a.resize(size);
         for(auto& x:a[0].out)x=1;
         for(int i=1;i<size;i++){
#ifdef OFFSET_MEMO
            if(!lookup(i,d,a[i])){
#else
            Mask v=base(i,-1,d);
            if(!t.local(v)){
#endif
               for(int j=0;j<15;j++)a[i].out[j]=Tree::full(j);
               if(tested>=limit)continue;
               tested++;
               C z=pos(i);
               Seed h{-1,lround(H*(t.g.c+real(z))),lround(H*imag(z))};
               if(abs(h.frac)>3*H||abs(h.len)>3*H)continue;
               t.obs.clear();
               ck(!extract(i,-1,d,z,0));
               if(callback(h,d))return true;
               continue;
            }
#ifndef OFFSET_MEMO
            for(int j=0;j<15;j++){
               int back=Tree::flip(j);
               int x=v.a[back];v.a[back]=Tree::full(back);
               a[i].out[j]=t.infer(v,back);
               v.a[back]=x;
            }
#endif
         }
         if(tested>=limit)break;
      }
      return false;
   }
};
