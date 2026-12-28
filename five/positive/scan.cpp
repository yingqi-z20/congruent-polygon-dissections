#include "edge.hpp"
#include "shift.hpp"
struct Domain {
    int side=3;
    Region v;
    Bands b;
    I G=0;
    bool read(const string& line){
       istringstream in(line);string s;
       in>>s;if(s!="open"&&s!="edge")return false;
       int dim;
       if(s=="edge")in>>side;
       in>>dim>>G;
       ck(side>=1&&side<=3&&G>0&&G<=N);
       while(in>>s&&s!="T"){
          I x=stoll(s),y,z;
          ck(bool(in>>y>>z)&&x>=0&&x<=y&&z>0&&Z(x)+y<=Z(11)*z);
          v.v.push_back({x,y,z});
       }
       ck(s=="T"&&v.dim()==dim&&!v.v.empty());
       I x,y;
       while(in>>x){ck(bool(in>>y)&&0<=x&&x<y&&y<=N);b.push_back({x,y});}
       ck(in.eof()&&!b.empty());
       return true;
    }
};
struct Scan:Bank{
    Context C;
    int R=4,gran=8,budget=240,filter=7;
    I lim=F/128,cap=40;
    int verbose=0;
    I domains=0,trials=0,calls=0,open=0,over=0,probes=0;
    I tiny=0,shifts=0,normalized=0;
    Limits L;
    Scan(int m):C(m,4-m){ck(m==1||!m);}
    static double cpu(){return double(clock())/CLOCKS_PER_SEC;}
    static void output(const Region&V,int mask,I G,const Bands&B){
        cout<<"edge "<<mask<<" "<<V.dim()<<" "<<G;
        for(auto p:V.v)cout<<" "<<p.x<<" "<<p.y<<" "<<p.h;
        cout<<" T";for(auto b:B)cout<<" "<<b.l<<" "<<b.r;
        cout<<endl;
    }
    void scan(const Region&V,int mask,I G,const Bands&B,int dep=0){
       ck(dep<180);++domains;
       auto a=V.bounds(1,0),b=V.bounds(0,1);
       I ws=max(a.width(),b.width());
       if(b.l>=10*F||b.r<=F)return;
       // The Y assignment at p_{-1} forces L_{-a}=1. The nearest two
       // supporting normals at the long chord endpoint give c < 9/25.
       if(C.m==1&&a.r<=F/32&&b.l>N/2&&b.r<7*F&&G<=4*F){
           ck(25*(sn(31*F/64)-2)>9*(sn(95*F/64)+2));
           ck(25*(H()+2)*(U-sn(3*F/2)+2)<9*(co(3*F/2)-2)*U);
           tiny++;return;
       }
       Gap&gg=get(V,filter); gg.set(V);
       gg.maxsteps=900;
       if(!gg.trial(F,F)||(C.m&&!gg.trial(3*F,0)))return;
       for(I x:{5*F,4*F,3*F,5*F/2,2*F,3*F/2}){
          if(x>=G||x<=(2*C.m+1)*F)continue;
          if(!gg.trial(x,0))G=x;else break;
       }
       if(!L.refine(gg,C.A,G,C.m,C.d))return;
       for(int j:C.A)if(j&&!Density(V,j).restrict(L.c))return;
       Gap&g=get(V,R);g.set(V);
       Search h(R,g);
       Cover sub(C,V,h);
       Bands next[2];
       I stop=max(lim,ws);
       auto check=[&](auto&&self,int side,Arc t)->void{
          if(!C.normals(V,t))return;
          if(!C.m&&Shift::skip(V,t,G,side)){shifts++;return;}
          bool leaf=ws<=lim&&t.width()<=stop;
          if(t.width()<=F/3){
              sub.cap=leaf?cap:max(I(4),cap/4);
              sub.budget=leaf?budget:max(50,budget/3);
              bool pass=sub.run(side,t,G,leaf?gran:min(gran,4),L.c);
              ++trials;calls+=sub.used;over+=sub.hit;
              if(!pass)return;
              if(leaf&&verbose)cerr<<fixed<<setprecision(8)<<"cell "<<steps(a.mid())<<" "<<steps(b.mid())<<" t "<<steps(t.mid())<<" w "<<steps(stop)<<" h"<<int(sub.hit)<<" c"<<sub.candidate[0]<<" v"<<sub.candidate[1]<<" "<<sub.candidate[2]<<" side "<<side<<" calls "<<sub.used<<"\n";
          }
          if(t.width()>stop){
              self(self,side,{t.l,t.mid()});self(self,side,{t.mid(),t.r});
          }else{
              auto &o=next[side];
              if(!o.empty()&&o.back().r==t.l)o.back().r=t.r;
              else o.push_back(t);
          }
       };
       for(int side=0;side<2;side++)if(mask&(1<<side)){
          sub.last=-1;
          for(Arc t:B)check(check,side,t);
       }
       probes+=h.attempts;normalized+=sub.normalized;
       for(int side=0;side<2;side++){
          if(next[side].empty())continue;
          if(ws<=lim){open++;output(V,1<<side,G,next[side]);continue;}
          Ray cut=a.width()>=b.width()?Ray{F,0,-a.mid()}:Ray{0,F,-b.mid()};
          V.divide(cut,[&](const Region&q,int){scan(q,1<<side,G,next[side],dep+1);});
       }
    }
};
int main(int argc,char**argv){
    ck(argc>=3);
    Scan v(atoi(argv[1]));
    Shift::constants();
    I n=atoi(argv[2]);ck(n>=4&&n<=F/4);v.lim=F/n;
    if(argc>=4)v.R=atoi(argv[3]);
    if(argc>=5)v.gran=atoi(argv[4]);
    if(argc>=6)v.cap=atoi(argv[5]);
    if(argc>=7)v.budget=atoi(argv[6]);
    if(argc>=8)v.verbose=atoi(argv[7]);
    ck(v.R>=1&&v.R<=24&&v.gran>0&&v.gran<=DEN&&v.cap>0&&v.budget>0);
    string line;
    int count=0;
    while(getline(cin,line)){
        Domain q;
        if(!q.read(line))continue;
        v.scan(q.v,q.side,q.G,q.b);
        count++;
    }
    ck(count>0);
    cout<<"scan m "<<v.C.m<<" jobs "<<count<<" domains "<<v.domains<<" tiny "<<v.tiny<<" shifts "<<v.shifts<<" near "<<v.normalized<<" trials "<<v.trials<<" nodes "<<v.calls<<" probes "<<v.probes<<" over "<<v.over<<" open "<<v.open<<" cpu "<<Scan::cpu()<<endl;
    return v.open?1:0;
}
