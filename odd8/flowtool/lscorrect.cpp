#define main old_main
#include "projected.cpp"
#undef main
struct Least:Solver{
 vec x,r,cs,rs;
 void prepare(const char*path,double bound){
   x.resize(n+1);
   ifstream f(path,ios::binary);
   f.read((char*)(x.data()+1),sizeof(double)*n);
   if(!f)throw runtime_error("missing x");
   r.resize(m);cs.resize(n+1);rs.resize(m);
   double minval=getenv("MINVAL")?atof(getenv("MINVAL")):0.;
   double weight=getenv("WEIGHT")?atof(getenv("WEIGHT")):.25;
   for(int j=1;j<=n;j++)if(minval>0)x[j]=min(1-minval,max(minval,x[j]));
   for(int j=1;j<=n;j++)cs[j]=sqrt(wt[j])*(min(x[j],1-x[j])<=bound?weight:1.);
   for(int i=0;i<m;i++){
     auto w=a[i];double t=0,b=w.b;
     for(int j=w.i;j<w.j;j++){
       int c=col[j];
       b-=c>0?x[c]:-x[-c];
       t+=cs[abs(c)]*cs[abs(c)];
     }
     rs[i]=t?1./sqrt(t):0.;
     r[i]=b*rs[i];
   }
 }
 void applyA(const vec&v,vec&o){
   for(int i=0;i<m;i++){
     auto w=a[i];double b=0;
     for(int j=w.i;j<w.j;j++){
       int c=col[j];b+=c>0?v[c]:-v[-c];
     }
     o[i]=b*rs[i];
   }
 }
 void applyT(const vec&v,vec&o){
   for(int j=1;j<=n;j++){
     double b=0;
     for(int i=ptr[j];i<ptr[j+1];i++){
       int c=row[i];b+=c>0?v[c-1]:-v[-c-1];
     }
     o[j]=b*cs[j];
   }
 }
 void run(int iters,const char*path,int freq){
   vec u(n+1),p(n+1),t(n+1),y(n+1),r0(m),v(m);
   auto t0=chrono::steady_clock::now();
   for(int i=0;i<m;i++)r0[i]=r[i]*rs[i];
   applyT(r0,u);p=u;
   double norm=dot(u,u);
   for(int k=1;k<=iters;k++){
      for(int j=1;j<=n;j++)t[j]=p[j]*cs[j];
      applyA(t,v);
      double alpha=norm/dot(v,v);
      for(int j=1;j<=n;j++)y[j]+=alpha*t[j];
      for(int i=0;i<m;i++)r0[i]=(r[i]-=alpha*v[i])*rs[i];
      applyT(r0,u);
      double newnorm=dot(u,u);
      double beta=newnorm/norm;norm=newnorm;
      for(int j=1;j<=n;j++)p[j]=u[j]+beta*p[j];
      if(k%freq==0||k==iters){
        vec z(n+1);int bad=0;double low=1,hi=0,md=0,peak=0;
        for(int j=1;j<=n;j++){
          double w=z[j]=x[j]+y[j];
          low=min(low,w);hi=max(hi,w);md=max(md,abs(y[j]));
          bad+=w<=0||w>=1;
        }
        for(int i=0;i<m;i++)if(rs[i])peak=max(peak,abs(r[i]/rs[i]));
        cerr<<k<<" r "<<sqrt(dot(r,r))<<" peak "<<peak<<" dual "<<sqrt(norm)<<" bounds "<<low<<" "<<hi<<" dx "<<md<<" bad "<<bad<<" time "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;
        save(z,path);
        if(!(peak>1e-11))return;
      }
   }
 }
};
int main(int argc,char**argv){
 Least f;f.load(argv[1]);f.prepare(argv[2],argc>5?atof(argv[5]):0);
 f.run(atoi(argv[4]),argv[3],argc>6?atoi(argv[6]):100);
}
