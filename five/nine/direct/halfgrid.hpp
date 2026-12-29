#pragma once
#include "halfexact.hpp"
namespace half {
// All floating point steps here only propose paths for the integer validator.
struct Grid {
    Finder& f;
    struct Cell {int child[12],r[2];};
    struct Step {unsigned char a[12];};
    vector<Cell> c;
    vector<vector<Step>> step;
    int N,L,M;
    Grid(Finder& s):f(s){}
    C pos(int k)const{ --k;return C(double(k%L-M)/N,double(k/L-M)/N); }
    int near(C x)const{
        int a=int(round(real(x)*N))+M,b=int(round(imag(x)*N))+M;
        return a<0||b<0||a>=L||b>=L?0:1+b*L+a;
    }
    Check::Set base(int k,int d,int skip){
        Check::Set b;
        if(!k){b.req[0]=b.req[1]=1;return b;}
        b.req[0]=c[k].r[0];b.req[1]=c[k].r[1];
        if(d)for(int i=0;i<12;i++)if(i!=skip)b.slot[i]=step[d-1][c[k].child[i]].a[i];
        return b;
    }
    static int flip(int j){return (j+6)%12;}
    int extract(int k,int d,int skip,C z,K path){
        auto b=base(k,d,skip);
        int val=b.allow(skip);
        for(int i=0;i<12;i++)if(b.slot[i]!=3){
            int r=b.slot[i];b.slot[i]=3;
            if(b.allow(skip)==val)continue;
            b.slot[i]=r;
            must(k&&d);
            must(r==extract(c[k].child[i],d-1,flip(i),f.next(z,i),16*path+i+1));
        }
        for(int i=0;i<2;i++)if(b.req[i]!=3){
            int r=b.req[i];b.req[i]=3;
            if(b.allow(skip)==val)continue;
            b.req[i]=r;
            int l=0;
            if(r==1){
                C t=i?-z:z;
                for(int j=1;j<9;j++)if(real(t*f.n[j])>real(t*f.n[l]))l=j;
            }
            f.obs.push_back({path,i,r-1,l});
        }
        return val;
    }
    // Mask recurrence for the five equations, using the common Z as separator.
    struct Row{
        int a=0,h[3][4]={};
        void fill(int code,bool src){
            int t[4]={code&3,(code/4)&3,(code/16)&3,(code/64)&3};
            for(int j=0;j<(src?8:4);j++){
                int mask[3]={1<<(j&1),1<<(j/2&1),1<<(j/4&1)};
                int n=(j&1)+(j/2&1)+(j/4&1);
                for(int z=0;z<2;z++){
                    if(n>1||(src?!(t[3]&(1<<(n+z))):n!=z))continue;
                    int bad=0;
                    for(int k=0;k<(src?3:2);k++)if(!(mask[k]&t[k]))bad|=1<<k;
                    if(!bad)a|=1<<z;
                    for(int k=0;k<3;k++)for(int m=1;m<4;m++)if(!(bad&~(1<<k))&&(m&(1<<z)))h[k][m]|=mask[k];
                }
            }
        }
    };
    struct Predict {
        Row src[256],dst[16];
        Predict(){for(int i=0;i<256;i++)src[i].fill(i,true);for(int i=0;i<16;i++)dst[i].fill(i,false);}
        bool fill(const Check::Set& b,Step& s)const{
            auto q=b.slot;
            auto &a=src[q[0]+4*q[1]+16*q[2]+64*b.req[0]],&d=src[q[3]+4*q[4]+16*q[5]+64*b.req[1]];
            auto &e=dst[q[6]+4*q[9]], &f=dst[q[7]+4*q[10]],&g=dst[q[8]+4*q[11]];
            int m=a.a&d.a&e.a&f.a&g.a;
            if(!m)return false;
            for(int i=0;i<3;++i){
                s.a[i+6]=a.h[i][d.a&e.a&f.a&g.a];s.a[i+9]=d.h[i][a.a&e.a&f.a&g.a];
            }
            for(int i=0;i<=3;i+=3){
                s.a[i]=e.h[i/3][a.a&d.a&f.a&g.a];s.a[i+1]=f.h[i/3][a.a&d.a&e.a&g.a];s.a[i+2]=g.h[i/3][a.a&d.a&e.a&f.a];
            }
            return true;
        }
    };
    template<class F> bool go(int n,int depth,double e,int cap,F visit){
        N=n;M=N+1;L=2*M+1;int Hc=L*L+1;
        c.resize(Hc);step.clear();step.resize(depth+1);
        for(int k=1;k<Hc;k++){
            C z=pos(k);
            for(int j=0;j<2;j++){
                double a=-2;
                for(C v:f.n)a=max(a,real((j?-z:z)*v));
                c[k].r[j]=a<f.ap-e?2:a>f.ap+e?1:3;
            }
            for(int i=0;i<12;i++)c[k].child[i]=near(f.next(z,i));
        }
        static const Predict pred;
        int count=0;
        for(int d=0;d<=depth;d++){
            auto& r=step[d];r.resize(Hc);
            for(auto& i:r[0].a)i=1;
            for(int k=1;k<Hc;k++){
                auto b=base(k,d,-1);
                if(pred.fill(b,r[k]))continue;
                for(auto& x:r[k].a)x=3;
                C z=pos(k);
                Point p{lround(H*z.real()),lround(H*z.imag())};
                if(abs(p.x)>H||abs(p.y)>H)continue;
                f.obs.clear();must(extract(k,d,-1,z,0)==0);
                if(visit(p,d)||++count>=cap)return true;
            }
        }
        return false;
    }
};
}
