#pragma once
#include "read.hpp"
struct Fixed {
    int n,b,e; // alpha=360*b/n, mother vertices (2*l+e)*pi/n
    Box point(Box z) const {
        I q=TURN*b;
        check(z.l*n<=q&&q<=z.r*n);
        z.l=q/n;z.r=up(q,n);
        return z;
    }
    Bound range(Box z) const {
        Bound m(point(z),n);
        // 3.1415 < pi.  U*l <= U^2*(1-cos(pi/n)) in integer units.
        I f=I(31415)*U/(10000*n);
        I l=(f*f/(2*U))*(12*U-m.x2)/(12*U);
        if(z.chart) {
            m.rmin=max(m.rmin,l*U/CUT);
            if(z.b)m.cmin=l*U/z.b;
        } else {
            m.rmin=l*U/z.b;
        }
        m.ng=normals(n);
        m.theta=2;
        m.theta2=1;
        return m;
    }
    Seed adjust(Seed s) const {
        if(s.phase) {
            I k=(2*n*s.angle+(1-e)*TURN)/(2*TURN);
            I j=(2*k+e)%(2*n);
            s.angle=j*TURN/(2*n);
        }
        return s;
    }
    bool excludes(Box z,Seed s,const Logic& g) const {
        Bound q=range(z);
        if(q.rmin>q.rmax||q.cmin>q.cmax)return true;
        return Tree(q,g).excludes(adjust(s));
    }
};

template<class V>
void exceptions(istream& in,V handle) {
    long long pass=0,failed=0,total=0;
    atlas(in,[&](int id,int type,const Logic& g,const Box& b,Seed s){
        int cutoff=0;
        for(int n:{31,61,121,241,N0})if(Tree(Bound(b,n),g).excludes(s)){cutoff=n;break;}
        check(cutoff>0);
        for(int n=31;n<cutoff;n++)if(gcd(n,30)==1) {
            // All rational multiples of a turn in this closed angle interval.
            for(int j=int(up(b.l*n,TURN));j*TURN<=b.r*n;j++)if(gcd(n,j)==1){
                total++;
                if(Tree(Bound(Fixed{n,j,0}.point(b),n),g).excludes(s)) { pass+=2;continue; }
                for(int e:{0,1}){
                    Fixed a{n,j,e};
                    if(a.excludes(b,s,g)){pass++;continue;}
                    failed++;
                    handle(id,type,g,b,s,a);
                }
            }
        }
    });
    cerr<<"rational angles "<<total<<" signed direct "<<pass<<" extra "<<failed<<endl;
}
