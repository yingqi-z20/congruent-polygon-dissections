#pragma once
#include "hallmany.hpp"
#include <iostream>
#include <array>
#include <cassert>
#include <numeric>
// P has vertices 1,z,...; boundary points and degeneracies are not used for certification.
// Inner K by apothem. phase=0 normals 1, U,...; phase=1 vertices on these rays.
// D_m, H of order rx*b, K0 of order ry*a. sr is index of source reflection,
// tr is index of target reflection. If tr!=0 we rotate the copy of P accordingly.
struct Model:Layers{
 int n,m,b,a,rx,ry,sr,tr,phase,p0,q0;
 double cost,cosp,gamma,rate,R=1;
 double ra,rb,rc=0,rlo=0,rhi=0;
 Z shift,Tx,Tp;
 vector<Z> U,XN,PN;
 vector<Z> targetFactor;
 void initModel(int N,int M,int B,int A,int RX,int RY,int Phase,int sr0=0,int tr0=0,double radius=1.){
   n=N;m=M;b=B;a=A;rx=RX;ry=RY;phase=Phase;sr=sr0;tr=tr0;R=radius;
   assert(m%a==0&&m%b==0&&n%a==0);
   p0=m/b;q0=m/a;
   cost=cos(pi/m);cosp=cos(pi/n);
   gamma=(n*sin(pi/n)*cosp)/(m*tan(pi/m));
   rate=double(b*rx)/(b*rx+a*ry);
   Tx=polar(1.,phase*pi/m);Tp=polar(1.,tr*pi/m);
   U.resize(m);XN.resize(m);PN.resize(n);
   for(int j=0;j<m;j++){U[j]=polar(1.,j*2*pi/m);XN[j]=Tx*U[j];}
   for(int j=0;j<n;j++)PN[j]=polar(1.,(1+2*j)*pi/n)*Tp;
   targetFactor.resize(q0);
   for(int j=0;j<q0;j++)targetFactor[j]=conj(U[j]);
 }
 void apply(Z z,int s){
   sr=s;shift=z;
   initLayers(p0*(3-rx),q0*(3-ry));
   for(int j=0;j<m;j++){
     edge(z*U[j],j%p0,j%q0);
   }
   for(int j=0;j<m;j++){
     int h=(rx==2)?(j+m-sr)%p0:p0+(j+m-sr)%p0;
     int k=(ry==2)?(j+m-tr)%q0:q0+(j+m-tr)%q0;
     edge(conj(z)*U[j],h,k);
   }
 }
 void shape(double inner,double core=0){
    rb=inner;rc=core;
    ra=sqrt(rate*gamma*R*R+rb*rb-rc*rc);
 }
 double px(Z z)const{
   double h=0;
   if(m%2==0)for(int j=0;j<m/2;j++)h=max(h,abs((z*conj(XN[j])).real()));
   else for(auto u:XN)h=max(h,(z*conj(u)).real());
   return h;
 }
 double pp(Z z)const{
   double h=0;
   if(n%2==0)for(int j=0;j<n/2;j++)h=max(h,abs((z*conj(PN[j])).real()));
   else for(auto u:PN)h=max(h,(z*conj(u)).real());
   return h/cosp;
 }
 bool inside(Z z)const{
   double t=px(z);return (t<ra&&t>=rb&&(t>=rhi||t<rlo))||t<rc;
 }
 bool valid(Z z,int g)const override{
   if(g<p)return inside(z);
   return !inside(z)&&pp(z*targetFactor[(g-p)%q0])<R;
 }
 bool possible()const{
   if(ra>=R*cost+1e-9||ra<=rb||rb<rc)return false;
   for(int j=0;j<m;j++)if(pp(ra*polar(1.,(1+phase+2*j)*pi/m)/cost)>R+1e-10)return false;
   return true;
 }
 int degree(Z x,int g)const{
   int h=0;for(int j:groups[g]){
     if(g<p)h+=valid(x+dirs[j],end[j]);
     else h+=valid(x-dirs[j],hue[j]);
   }
   return h;
 }

 vector<Z> xs,ys;
 void take(int k=60,bool dense=false){
   xs.clear();ys.clear();vector<double> cuts{.0000001,.9999999,.35,.7};
   if(dense)for(int i=1;i<20;i++)cuts.push_back(i*.05);
   for(double w:cuts)for(int j=0;j<=k;j++){
     Z u=polar(1.,(2.*pi/b)*j/k),v=polar(1.,(2.*pi/a)*j/k);
     double c=px(u),d=px(v),t=R/pp(v);
     if(rhi>rlo){
       xs.push_back(u*((rlo*w+rb*(1-w))/c));
       xs.push_back(u*((ra*w+rhi*(1-w))/c));
       ys.push_back(v*((rlo*(1-w)+rhi*w)/d));
     }else xs.push_back(u*((ra*w+rb*(1-w))/c));
     if(rc>0)xs.push_back(u*((rc*w)/c));
     ys.push_back(v*(ra/d*(1-w)+w*t));
     if(rb>rc)ys.push_back(v*((rc*(1-w)+rb*w)/d));
   }
 }
 bool fast(int minD=2){
   for(int j=0,k=min(xs.size(),ys.size());j<k;j++)if(degree(xs[j],0)<minD||degree(ys[j],p)<minD)return false;
   for(int j=ys.size();j<int(xs.size());j++)if(degree(xs[j],0)<minD)return false;
   for(int j=xs.size();j<int(ys.size());j++)if(degree(ys[j],p)<minD)return false;
   return true;
 }
 int halls(int h,int count,int margin,int cap){
   mt19937 gen(2125316);
   uniform_real_distribution<double> w;
   int best=0;
   for(int j=0;j<count;j++){
      bool target=j%2;
      Z x=target?ys[gen()%ys.size()]:xs[gen()%xs.size()];
      if(!valid(x,target?p:0))continue;
      int r=check(x,target?p:0,h,margin,cap);
      if(r<0)return r;
      best=max(best,r);
   }
   return best;
 }
};
