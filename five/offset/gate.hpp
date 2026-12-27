// 三个置换后的位置及一对镜像。这里只使用原型可能出现的位置。
#include "plane.hpp"
struct Gate{
   int n,beta;
   double ap,c,e,eps;
   C v,b,eta[6],u,normal[48],p0[48];
   vector<int> note;
   static constexpr int UD=100000,REV=100001,PAIRS=100002;
   Gate(int n,int f):n(n),beta(f){
      ck(n>=5&&n<=40&&(beta==0||beta==1));
      for(int j=0;j<6;j++)eta[j]=polar(1.,j*pi/3);
      u=polar(1.,2*pi/n);ap=cos(pi/n);
      for(int j=0;j<n;j++){
         normal[j]=polar(1.,-(2*j+1)*pi/n);
         p0[j]=polar(1.,2*j*pi/n);
      }
   }
   void set(const Box& z){
      c=z.at(0);e=z.at(3);v=polar(1.,pi*z.at(4));b=C(z.at(1),z.at(2));
   }
   double top(C x,int& idx)const{
      double y=0.;idx=-1;
      for(int i=0;i<n;i++){
         double r=real(x*normal[i]);if(r>y)y=r,idx=i;
      }
      return y-ap;
   }
   C T(C x)const{return -(beta?conj(x):x)-e;}
   int K(C x)const{
      double h=eps;int at=-1;
      C images[4]={c+eta[1]*x,c+eta[5]*x,c+e+x,v*(b-x)};
      for(int i=0;i<4;i++){
         if(norm(images[i])<=(ap+h)*(ap+h))continue;
         int l;double m=top(images[i],l);
         if(m>h)h=m,at=n*i+l;
      }
      return at;
   }
   int envelope(C z)const{
      double h=eps;int q=-1;
      for(int j=0;j<6;j++)for(int k=0;k<3;k++){
         C y=c+eta[j]*z-eta[2*k]*e;
         if(norm(y)<=(ap+h)*(ap+h))continue;
         int l;double m=top(y,l);
         if(m>h)h=m,q=(3*j+k)*n+l;
      }
      return q;
   }
   template<bool R> void mark(int i){if(R)note.push_back(i);}
   template<bool R> bool fail(C w){
      int k=K(w);if(k>=0){mark<R>(k);return true;}
      k=K(T(w));if(k>=0){mark<R>(4*n+k);return true;}
      int p=envelope(w+eta[1]*e);
      if(p<0)return false;
      int q=envelope(w+eta[5]*e);
      if(q<0)return false;
      mark<R>(UD);mark<R>(p);mark<R>(q);return true;
   }
   template<bool R> bool chain(C w,int d){
      if(!d)return false;
      auto size=note.size();
      mark<R>(PAIRS);
      for(int r:{2,4}){
         C x=eta[r]*conj(w);
         if(fail<R>(x)||chain<R>(T(x),d-1))continue;
         if(R)note.resize(size);
         return false;
      }
      return true;
   }
   template<bool R> bool Z(C w,int d){
      if(fail<R>(w)||chain<R>(w,d))return true;
      mark<R>(REV);
      return chain<R>(T(w),d);
   }
   template<bool R> bool check(Seed seed,int d){
      if(R)note.clear();
      C p=p0[seed.k]*(1.+double(seed.frac)/H*(u-1.));
      for(C w:{b-p*conj(v),b-conj(p*v),eta[5]*(p-c),eta[1]*(p-c),p-c-e}){
         int j=K(w);
         if(j<0){
            j=K(conj(w));if(j<0)return false;j+=4*n;
         }
         mark<R>(j);
      }
      for(C w:{b-p*conj(v),b-conj(p*v),c-p,eta[2]*(c-p),eta[4]*(c-p)})
          if(!Z<R>(w,d))return false;
      return true;
   }
   bool trySeed(Seed seed,int d,double margin){
      eps=margin;
      return check<false>(seed,d)&&check<true>(seed,d);
   }
};

struct Check{
   const Tab& t;const vector<int>& rule;
   int n,beta;size_t pos=0;Cert a;
   Check(const Tab& x,int f,const vector<int>& rd):t(x),rule(rd),n(x.n),beta(f){a.a=t.a;}
   int pop(){ck(pos<rule.size());int j=rule[pos++];ck(j>=0);return j;}
   void flip(Expr& w){
      w.turn(6*n,0,beta?-1:1);
      w.add(4,6*n);
   }
   void K(Expr x,int j){
      ck(j<4*n);
      int k=j/n;
      if(k<3){
         if(k<2)x.turn(k? -2*n:2*n);
         else x.add(4);
         x.add(1);
      }else{
         x.turn(6*n,1);x.add(2,0,1);x.add(3,3*n,1);
      }
      a.q.emplace_back(t,x,j%n);
   }
   // 逐条核实拒绝属于 Z 的理由
   void Z(Expr w,int d,bool root){
      ck(d>=0&&d<=10);
      int q=pop();
      if(q==Gate::REV){
         ck(root);flip(w);q=pop();
         ck(q==Gate::PAIRS);
      }
      if(q==Gate::PAIRS){
         for(int k:{4,8}){
            Expr z=w;z.turn(k*n,0,-1);
            ck(pos<rule.size());
            if(rule[pos]==Gate::PAIRS)flip(z);
            Z(z,d-1,false);
         }
      }else if(q==Gate::UD){
         for(int k:{2,-2}){
             int l=pop();ck(l<18*n);
             Expr z=w;z.add(4,k*n);
             z.turn(2*n*(l/(3*n)));z.add(1);
             z.add(4,6*n+4*n*((l/n)%3));
             a.q.emplace_back(t,z,l%n);
         }
      }else{
         ck(q<8*n);
         if(q>=4*n)flip(w);
         K(w,q%(4*n));
      }
   }
   Cert get(Seed h){
      ck(0<=h.k&&h.k<n&&0<=h.frac&&h.frac<=H);
      for(int i=0;i<10;i++){
         Expr x;
         x.add(0,12*h.k,0,H-h.frac);
         x.add(0,12*h.k+12,0,h.frac);
         int j=i%5;
         if(j<2){
            if(j==1)x.reflect();
            x.turn(6*n,-1);x.add(2);x.add(3,3*n);
         }else{
            x.add(1,6*n);
            if(i>=5)x.turn(6*n+4*n*(j-2));
            else if(j==4)x.add(4,6*n);
            else x.turn((j==2?-2:2)*n);
         }
         if(i<5){
            int q=pop();ck(q<8*n);
            if(q>=4*n)x.reflect();
            K(x,q%(4*n));
         }else Z(x,10,true);
      }
      ck(pos==rule.size());
      return std::move(a);
   }
};
