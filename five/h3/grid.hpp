// 求解深层有限树时复用邻近点的试探结果。所有清单仍须用 exact.hpp 做最终检查。
#ifndef SLOW_PREDICTION
#include "lookup.hpp"
#endif
struct Space{
    Finder& t;
    using Word=uint64_t;
    struct Mask: Local::Data{
       int local(){
          int m=3;
          for(int j:{0,3}){
             int a=child[j],b=child[j+1],c=child[j+2];
             m&=(a&b&c&1)|((((a&2)&&(b&c&1))||((b&2)&&(a&c&1))||((c&2)&&(a&b&1)))?2:0);
          }
          for(int k=0;k<3;k++){
             int x=child[k+6],y=child[k+9],f=req[k];
             int r=(x&y&1)?f:0;
             if((f&2)&&(((x&1)&&(y&2))||((x&2)&&(y&1))))r|=1;
             m&=r;
          }
          return m;
       }
       int infer(int back){
          if(back<0)return local()?3:0;
          int k=child[back];
          child[back]=1;int r=local()?1:0;
          child[back]=2;if(local())r|=2;
          child[back]=k;return r;
       }
    };
    C shift[12],m[4];
    Space(Finder&f):t(f){}
    void setup(){
       for(int i:{0,1}){
          m[i]=t.r[i];m[2+i]=t.r[i^1];
          for(int k=0;k<3;k++){
             int u=3*i+k;shift[u]=t.t[i]*conj(t.w[k]);
             shift[6+u]=-shift[u]*m[2+i];
          }
       }
    }
    C next(C z,int i)const{return z*m[i/3]+shift[i];}
    int where(C z,int k)const{
       C x=t.c+t.w[k]*z;
       double h=norm(x);
       if(h<(t.ap-t.eps)*(t.ap-t.eps))return 2;
       if(h>(1+t.eps)*(1+t.eps))return 1;
       double v=-2.;
       for(int j=0;j<t.n;j++)v=max(v,real(x*t.normals[j]));
       return v>t.ap+t.eps?1:v<t.ap-t.eps?2:3;
    }
    static int flip(int i){return (i+6)%12;}
   int N,L,K,size;
   struct Step{
      unsigned char out[12];
   };
   struct Cell{
      int child[12];
      unsigned char p[3];
   };
   vector<vector<Step>> layer;
   vector<Cell> cells;
   int tested=0,level=0,num=0;

   C pos(int id)const{
      must(id>=1);
      --id;return {double(id%L-K)/N,double(id/L-K)/N};
   }
   int nearest(C v)const{
      int i=int(nearbyint(N*real(v)))+K,j=int(nearbyint(N*imag(v)))+K;
      if(i<0||j<0||i>=L||j>=L)return 0;
      return 1+j*L+i;
   }
   Mask base(int id,int back,int dep){
      Mask a;
      if(!id){for(int&x:a.req)x=1;return a;}
      Cell& c=cells[id];
      for(int j=0;j<3;j++)a.req[j]=c.p[j];
      if(dep)for(int j=0;j<12;j++)if(j!=back)a.child[j]=layer[dep-1][c.child[j]].out[j];
      return a;
   }
   int extract(int id,int back,int dep,C z,Word w){
      Mask a=base(id,back,dep);
      int val=a.infer(back);
      for(int i=0;i<12;i++)if(a.child[i]!=3){
         int v=a.child[i];a.child[i]=3;
         if(a.infer(back)==val)continue;
         a.child[i]=v;
         must(dep>0&&id);
         int q=extract(cells[id].child[i],flip(i),dep-1,next(z,i),16*w+i+1);
         must(q==v);
      }
      for(int k=0;k<3;k++){
         int v=a.req[k];if(v==3)continue;
         a.req[k]=3;
         if(a.infer(back)==val)continue;
         a.req[k]=v;
         int l=-1;
         if(v==1){
            C y=t.c+t.w[k]*z;
            double u=-4.;
            for(int j=0;j<t.n;j++)if(real(y*t.normals[j])>u)u=real(y*t.normals[j]),l=j;
         }
         t.obs.push_back({w,k,v-1,max(0,l)});
      }
      return val;
   }
   template<class F> bool go(int scale,int maxlevel,double margin,int limit,F callback){
      must(maxlevel<=MAXD);setup();
      N=scale;K=int(ceil((1+abs(t.c)+.005)*N));L=2*K+1;
      size=1+L*L;
      cells.resize(size);
      t.eps=margin;
      for(int i=1;i<size;i++){
         C z=pos(i);Cell& c=cells[i];
         for(int j=0;j<3;j++)c.p[j]=where(z,j);
         for(int j=0;j<12;j++)c.child[j]=nearest(next(z,j));
      }
      tested=0;layer.clear();layer.resize(maxlevel+1);
#ifndef SLOW_PREDICTION
      static const Prediction pred;
#endif
      for(int d=0;d<=maxlevel;d++){
         level=d;
         auto& a=layer[d];
         a.resize(size);
         for(auto& x:a[0].out)x=1;
         for(int i=1;i<size;i++){
            Mask v=base(i,-1,d);
#ifndef SLOW_PREDICTION
            if(!pred.fill(v,a[i].out)){
#else
            if(!v.local()){
#endif
               for(int j=0;j<12;j++)a[i].out[j]=3;
               if(tested>=limit)continue;
               tested++;
               C z=pos(i);
               Point h{lround(H*(t.c+real(z))),lround(H*imag(z))};
               if(abs(h.x)>H||abs(h.y)>H)continue;
               t.obs.clear();
               must(!extract(i,-1,d,z,0));
               if(callback(h,d))return true;
               continue;
            }
#ifdef SLOW_PREDICTION
            for(int j=0;j<12;j++){
               int back=flip(j);
               int x=v.child[back];v.child[back]=3;
               a[i].out[j]=v.infer(back);
               v.child[back]=x;
            }
#endif
         }
         if(tested>=limit)break;
      }
      return false;
   }
};
