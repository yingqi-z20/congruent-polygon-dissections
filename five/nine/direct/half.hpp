// Direct placements Q, wQ, w^2 Q, t+uQ, -t-uQ. See the accompanying proof.
#pragma once
#include <algorithm>
#include <array>
#include <cmath>
#include <complex>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <stdexcept>
#include <vector>
#include <map>
namespace half {
using namespace std;
using C=complex<double>;
using I=int64_t;
using K=uint64_t;
using W=__int128_t;
constexpr double pi=3.14159265358979323846;
constexpr I H=I(1)<<25;
constexpr int MAXD=15;
void must(bool t) {if(!t)throw logic_error("failed check");}
struct Point {I x,y;};
struct Obs {K path; int sign,in,plane;};
struct Finder {
    C w[3],n[9],u,t;
    double ap=cos(pi/9),eps;
    vector<Obs> obs;
    Finder(){
        for(int k=0;k<9;++k)n[k]=polar(1.,-pi*(2*k+1)/9);
        for(int k=0;k<3;++k)w[k]=polar(1.,-pi*2*k/3);
    }
    void start(double x,double y,double a,double e){
        eps=e;t=C(x,y);u=polar(1.,a*pi/3);
    }
    struct Node {C p;int d;K path;};
    template<bool T> bool seen(Node q,int j,int need){
        C z=j?-q.p:q.p;
        double e=(!q.path&&j==0)?.0000002:eps;
        double a=norm(z);
        int l=-1;
        if(a<(ap-e)*(ap-e)){
            if(!need)return false;
        }else if(!T&&a>(1+e)*(1+e))return !need;
        else{
            double best=-1;
            for(int i=0;i<9;i++){
                double v=real(n[i]*z);
                if(v>best)l=i,best=v;
            }
            if(need?best>ap-e:best<ap+e)return false;
        }
        if(T)obs.push_back({q.path,j,need,l});
        return true;
    }
    C next(C p,int e)const{
        int j=e%6/3,k=e%3;
        C a=(j?-t:t)*w[k];
        return e<6?u*p+a:conj(u)*(p-a);
    }
    template<bool T> bool ban(Node q,int e,int v){
        if(!q.d)return false;
        size_t pos=T?obs.size():0;
        int j=e%6/3,k=e%3;
        Node z={next(q.p,e),q.d-1,T?(q.path*16+e+1):K(0)};
        if(e<6){ // The child is a target. Either it is active or both incoming values vanish.
            int alt=6+3*(1-j)+k;
            if(v){
                if(noZ<T>(z,2+k,1)||ban<T>(z,alt,0))return true;
            }else if(noZ<T>(z,2+k,0)&&ban<T>(z,alt,1))return true;
        }else{
            int a=3*j+(k+1)%3,b=3*j+(k+2)%3;
            if(v){
                if(seen<T>(z,j,0)||noZ<T>(z,j,0)||ban<T>(z,a,0)||ban<T>(z,b,0))return true;
            }else if(seen<T>(z,j,1)&&noZ<T>(z,j,1)&&ban<T>(z,a,1)&&ban<T>(z,b,1))return true;
        }
        if(T)obs.resize(pos);
        return false;
    }
    template<bool T> bool noZ(Node q,int skip,int v){
        size_t pos=T?obs.size():0;
        if(v){
            for(int j=0;j<2;j++)if(skip!=j&&seen<T>(q,j,0))return true;
            if(!q.d)return false;
            for(int k=0;k<3;k++)if(skip!=2+k){
                if(ban<T>(q,6+k,1)&&ban<T>(q,9+k,1))return true;
                if(T)obs.resize(pos);
            }
            if(q.d>1)for(int e=0;e<6;++e)if(e/3!=skip&&ban<T>(q,e,0))return true;
        }else{
            if(!q.d)return false;
            for(int j=0;j<2;++j)if(skip!=j){
                if(seen<T>(q,j,1)&&ban<T>(q,3*j,1)&&ban<T>(q,3*j+1,1)&&ban<T>(q,3*j+2,1))return true;
                if(T)obs.resize(pos);
            }
            if(q.d>1)for(int e=6;e<12;++e)if(e%3+2!=skip&&ban<T>(q,e,0))return true;
        }
        return false;
    }
    template<bool T> bool find(Point p,int d){
        if(T)obs.clear();
        Node z={C(double(p.x)/H,double(p.y)/H),d,0};
        return noZ<T>(z,-1,1)&&noZ<T>(z,-1,0);
    }
    bool search(Point p,int d){return find<false>(p,d)&&find<true>(p,d);}
};
}
