// Integer-angle neighborhoods. The normalizing factor is the maximum
// absolute value among c, Re v, Im v, alpha, beta, theta (angles in radians).
#include "../../oddsmall/negative11/normalize.hpp"
#include <iostream>
#include "cases.hpp"
namespace Near {
using namespace Dual;

using Dual::Row;
using Dual::Part;
int wrap(int k){return (k%11+16)%11-5;}

struct Check : Dual::Core {
    int a,b,t;
    bool narrow;
    Check(Local &h,int a,int b,int t) :
        Core(h,scale),a(a),b(b),t(t),narrow(a+b>=4) {
        must(h.R==7&&!h.half&&!h.D&&!h.E);
        assumption(0,-U);
        assumption(3,a==1&&b==4?U:-U);
        assumption(4,-U);
        if(a==b)assumption(3,U,4,-U);
        if(b==4)for(int s:{1,-1})assumption(3,5*s*U,4,7*s*U);
        roots.push_back({0,false,{}});
        for(int g=-2;g<=2;g++){
            Row r;
            r.a[0]=(a+b==1)?-U:0;
            r.a[1]=-cs(2*g*K);
            r.a[2]=-sn(2*g*K);
            r.a[D]=-16;
            rows.push_back(r);
            roots.push_back({g,true,{}});
            project(rows,g,true,0,0,1);
        }
    }
    void project(Part &out,int g,bool X,int i,int j,int e)const{
        // For a mark, its three images in Y (including the reflected one
        // after complex conjugation), and its image in the X chart.
        for(int dest=0;dest<4;dest++){
            bool prime=dest==3;
            int x=e*i+(dest==0),y=-e*j-(dest==1),z=e*X-prime;
            int f=abs(x)+abs(y)+abs(z);
            must(f<=18);
            int k=e*g+x*a+y*b+z*t;
            for(int s:{-1,1}){
                int n=2*k+s,u=2*e*g+s;
                Row r;
                if(X)r.a[1]=-cs(u*K),r.a[2]=-e*sn(u*K);
                else r.a[0]=-cs(u*K);
                if(prime)r.a[1]+=cs(n*K),r.a[2]+=sn(n*K);
                else r.a[0]+=cs(n*K);
                r.a[3]=s*x*sn(K);
                r.a[4]=s*y*sn(K);
                r.a[5]=s*z*sn(K);
                r.a[6]=-((I(2)*U*f*(f+3)+7*grid-1)/(7*grid)+128);
                out.push_back(r);
            }
        }
    }
    // Label i*a-j*b, of nominal value 0 modulo 11.
    bool nonzero(int i,int j)const{
        return (i-j)%6 || (i==j && i && a==b) || (!i && j) || (!j && i);
    }
    int create(const Anchor &p,int q,Part &out)override{
        auto [i,j]=G.xy[q/2];
        int e=q%2?-1:1;
        if(p.X){
            if(e>0&&!wrap(i*a-j*b)&&nonzero(i,j))return -1;
        }else{
            for(int r:G.col[q]){
                auto [u,v]=G.xy[r/2];
                int h=wrap(u*a-v*b);
                if(!h&&nonzero(u,v))return -1;
                if(abs(h)<=1){
                    for(int s:{1,-1})if(!h||s==h){
                        Row d;d.a[3]=-s*u*U;d.a[4]=s*v*U;
                        out.push_back(d);
                    }
                }
            }
            if(narrow){
                int k=wrap(e*(i*a-j*b)-t);
                if(abs(k)<2)return -1;
                if(abs(k)==2){
                    int s=k/2;
                    Row d;d.a[3]=-s*e*i*U;d.a[4]=s*e*j*U;d.a[5]=s*U;
                    out.push_back(d);
                }
            }
        }
        project(out,p.j,p.X,i,j,e);
        return 1;
    }
};
}
int main(){
    Local h(7,false);
    h.budget=600;
    int fail=0,count=0;
    for(auto box:Near::cases){
        Near::Check p(h,box.a,box.b,box.t);
        p.limit=20000;
        bool ok=!p.run();
        count++;
        fail+=!ok;
        std::cout<<"a "<<p.a<<" b "<<p.b<<" t "<<p.t<<" calls "<<p.calls<<" "<<(ok?"ok":"OPEN")<<std::endl;
    }
    std::cout<<"near "<<count<<" open "<<fail<<std::endl;
    return fail?1:0;
}
