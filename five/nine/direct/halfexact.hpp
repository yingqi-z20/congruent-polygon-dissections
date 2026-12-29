#pragma once
#include "half.hpp"
namespace half {
struct Check {
    // Bit 0/1 denotes that the corresponding binary value is allowed.
    struct Set {
        int req[2]={3,3},slot[12]={3,3,3,3,3,3,3,3,3,3,3,3};
        bool ok(int z)const{
            for(int r=0;r<5;r++){
                int lo=r<2?z:1-z,hi=lo;
                for(int i=0;i<12;i++)if((i<6?i/3:2+i%3)==r){
                    int v=slot[i];if(!v)return false;
                    lo+=v==2;hi+=v!=1;
                }
                int b=r<2?req[r]:2;
                if(!((b&1&&!lo)||(b&2&&lo<=1&&hi>=1)))return false;
            }
            return true;
        }
        int allow(int back){
            if(back<0)return (ok(0)||ok(1))?3:0;
            int old=slot[back];slot[back]=1;int m=ok(0)||ok(1);
            slot[back]=2;m+=2*(ok(0)||ok(1));slot[back]=old;return m;
        }
    };
    static bool impossible(const vector<Obs>& a){
        map<K,Set> t;t[0];
        for(auto r:a){
            must(r.sign==0||r.sign==1);
            must(r.in==0||r.in==1);
            t[r.path].req[r.sign]&=1<<r.in;
            for(K u=r.path;u;u/=16)t[u/16];
        }
        for(auto i=t.rbegin();i!=t.rend();++i){
            auto k=i->first;
            if(!k)return !i->second.allow(-1);
            int e=int(k%16)-1; must(e>=0&&e<12);
            t[k/16].slot[e]=i->second.allow((e+6)%12);
        }
        return false;
    }
};
struct Box {array<I,3> m,d;};
constexpr I U=I(1)<<31;
struct Trig {
    I a;
    I tab[MAXD*2+1][36];
    static I cosine(I j){
        // 10 degrees per H units.
        j%=36*H;if(j<0)j+=36*H;
        if(j>18*H)j=36*H-j;
        if(j>9*H)return -cosine(18*H-j);
        constexpr I M=I(1)<<44;
        I x=I(W(3141592653589793LL)*j*M/(W(18000000000000000LL)*H));
        I y=I(W(x)*x/M),b=M,c=M;
        for(int i=1;i<=11;i++){
            b=I(W(b)*y/(W(M)*(2*i-1)*(2*i)));
            c+=i%2?-b:b;
        }
        return c/(M/U);
    }
    explicit Trig(I angle):a(angle){
        must(0<=a&&a<=H/2);
        for(int i=-MAXD;i<=MAXD;i++)for(int j=0;j<36;j++)
            tab[i+MAXD][j]=cosine(j*H+6*i*a);
    }
    I get(int j,int i=0)const{must(abs(i)<=MAXD);return tab[i+MAXD][(j%36+36)%36];}
};
W mag(W x){return x<0?-x:x;}
struct Plane {
    I z=0,x=0,y=0;
    W g=0;
    I gx=0,gy=0;
    int b0=0,b1=0;
    // real(p u^i) + sum +/- real(t u^j w^k), projected on a signed normal
    Plane(const Trig& t,Point p,Obs r,int l){
        must(abs(p.x)<=H&&abs(p.y)<=H&&l>=0&&l<9);
        int ang=18*r.sign-4*l-2;
        int s=r.in?-1:1,i=0,depth=0,prev=-10;
        for(K k=r.path;k;k/=16){
            int e=int(k%16)-1;
            must(++depth<=MAXD&&e>=0&&e<12&&(e+6)%12!=prev);
            prev=e;
            int w=e<6?1:-1,v=i-(e>=6);
            int sign=s*w*(e%6<3?1:-1);
            int b=ang-12*(e%3);
            I c=t.get(b,v),d=t.get(b+9,v);
            x+=sign*c;y+=sign*d;
            gx+=sign*v*d;gy-=sign*v*c;
            b1+=v*v;
            i+=w;
        }
        I c=t.get(ang,i),d=t.get(ang+9,i);
        z=s*(p.x*c+p.y*d-H*t.get(2));
        g=W(s*i)*(p.x*d-p.y*c);b0=i*i;
    }
    bool covers(const Box& b,I h)const{
        I m=z+x*b.m[0]+y*b.m[1];
        I r=4096*H+abs(x)*b.d[0]+abs(y)*b.d[1];
        if(m<=r)return false;
        W q=mag(g+W(gx)*b.m[0]+W(gy)*b.m[1])+W(abs(gx))*b.d[0]+W(abs(gy))*b.d[1];
        W e=W(m-r)*H-q*h;
        if(e<=0)return false;
        I d2=2*b0*H+b1*(abs(b.m[0])+b.d[0]+abs(b.m[1])+b.d[1]);
        return 2*e*H>W(d2)*U*h*h;
    }
};
struct Cert {
    vector<Plane> p;
    I a;
    Point seed;
    vector<Obs> data;
    bool make(const Trig& t,Point z,const vector<Obs>& obs,const Box& b){
        must(Check::impossible(obs));
        data=obs;seed=z;a=t.a;
        p.clear();p.reserve(obs.size()*6);
        for(auto r:obs)if(!r.in)p.emplace_back(t,z,r,r.plane);
        for(auto r:obs)if(r.in)for(int l=0;l<9;l++)p.emplace_back(t,z,r,l);
        return covers(b);
    }
    bool covers(const Box& b){
        I rad=abs(a-b.m[2])+b.d[2];
        if(rad>H/4)return false;
        I h=(105*rad+99)/100;
        for(size_t i=0;i<p.size();i++)if(!p[i].covers(b,h)){
            if(i)swap(p[i],p[0]);
            return false;
        }
        return true;
    }
};
}
