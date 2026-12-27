// First-order filter for pole.md. No floating-point arithmetic.
// Each exponent is a linear form on (t2,t3,t4,t5,t6,c) over Z[r].
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <functional>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using I=int64_t;
using Orientations=array<int,7>;
using Vector=array<int,6>;
using Coeff=array<int,12>;
constexpr int Q=40353607;  // 7^9
int mod(I x,int m=7){int a=x%m;return a<0?a+m:a;}
int root(int x){
    for(int m=7;m<Q;m*=7)
        while((I(x)*x-x+1)%(7*m))x+=m;
    return x;
}
int dot(const Vector&x,const Vector&y){
    int a=0;for(int j=0;j<6;j++)a+=x[j]*y[j];return a;
}
struct Term {
    Vector x{},y{};
    Coeff v{};
    int sign=0;
};
vector<Term> expand(const Orientations&p,int which){
    // which=0 for D, 1 for D_0^+, 2 for D_0^-.
    // Replacing column 0 with an extra column at the end makes
    // a common overall sign change for the last two determinants.
    static int a[]={1,0,-1,-1,0,1},b[]={0,1,1,0,-1,-1};
    map<Coeff,int> T;
    function<void(int,int,Coeff,int)> rec;
    rec=[&](int h,int mask,Coeff v,int sign){
        if(h==6){T[v]+=sign;return;}
        for(int i=0;i<8;i++){
            int col=i==7?6:(h+p[i])%6;
            if((mask>>col)&1)continue;
            if(which==0?i==7:(col==0||(i==7&&h%2!=which-1)))continue;
            Coeff w=v;
            if(i>=2){w[i-2]+=a[h];w[i+4]+=b[h];}
            rec(h+1,mask|(1<<col),w,__builtin_parity(unsigned(mask>>col))?-sign:sign);
        }
    };
    rec(0,0,Coeff{},1);
    vector<Term> out;
    for(auto&[v,k]:T)if(k){
        Term z;z.sign=k;z.v=v;
        for(int j=0;j<6;j++){
            z.x[j]=mod(v[j]+3*v[j+6]);z.y[j]=mod(v[j]+5*v[j+6]);
        }
        out.push_back(z);
    }
    return out;
}
vector<Vector> points(){
    vector<Vector> out;
    function<void(int,Vector,bool,int)> rec;
    rec=[&](int j,Vector x,bool on,int sum){
        if(j==4){if(on){x[4]=mod(-sum);out.push_back(x);}return;}
        for(int a=0;a<=(on?6:1);a++){
            x[j]=a;rec(j+1,x,on||a,sum+a);
        }
    };
    rec(0,Vector{},false,0);
    assert(out.size()==400);return out;
}
using Table=array<int,49>;
using Gradient=array<Coeff,49>;
bool zero(const Table&A){
    return all_of(A.begin(),A.end(),[](int a){return a==0;});
}
Table histogram(const vector<Term>&T,const Vector&x,const Vector&y,Gradient*G=nullptr,int eps=1){
    Table A{};
    for(auto&z:T){
        int q=7*(dot(x,z.x)%7)+dot(y,z.y)%7;
        A[q]+=z.sign;
        if(G)for(int j=0;j<12;j++)(*G)[q][j]+=eps*z.sign*z.v[j];
    }
    return A;
}
bool active(const Table&A,int slope){
    for(int t=0;t<8;t++){
        int a=t==7?0:1,b=t==7?1:t;
        if((a+b*slope)%7==0||(a+2*b*slope)%7==0||(a+4*b*slope)%7==0)continue;
        int H[7]{};
        for(int j=0;j<49;j++)H[(a*(j/7)+b*(j%7))%7]+=A[j];
        for(int h:H)if(h)return false;
    }
    return true;
}
bool compatible(const Gradient&G,const Gradient&H,const Vector&x,int z){
    vector<Vector> rows={{1,1,1,1,1,-7}};
    for(auto A:{&G,&H})for(auto&v:*A)if(v!=Coeff{}){
        Vector w{};
        for(int j=0;j<6;j++)w[j]=mod(v[j]+I(z)*v[j+6],Q);
        rows.push_back(w);
    }
    int k=0;
    for(int m=Q;m>1;){
        int i=k,j=0;
        for(;i<int(rows.size());i++){
            j=0;while(j<6&&rows[i][j]%7==0)j++;
            if(j<6)break;
        }
        if(i==int(rows.size())){
            for(int t=k;t<int(rows.size());t++)for(int&q:rows[t])q/=7;
            m/=7;continue;
        }
        swap(rows[i],rows[k]);
        auto&r=rows[k];
        I q=0;for(int l=0;l<6;l++)q+=I(x[l])*r[l];
        if(q%7)return false;
        for(int t=k+1;t<int(rows.size());t++){
            auto&v=rows[t];int a=v[j];
            for(int l=0;l<6;l++)v[l]=(I(v[l])*r[j]-I(a)*r[l])%m;
        }
        k++;
    }
    return true;
}
void run(int id,const Orientations&p){
    auto D=expand(p,0),U=expand(p,1),V=expand(p,2);
    auto P=points();
    int r=root(3),s=root(5);
    int a=0,b=0,k=0,n=0;
    for(auto x:P)for(auto y:P){
        if(!zero(histogram(D,x,y)))continue;
        a++;
        Gradient G{};
        histogram(D,x,y,&G);
        for(int u=0;u<7;u++)for(int v=0;v<7;v++){
            x[5]=u;y[5]=v;
            auto A=histogram(U,x,y);
            if(A!=histogram(V,x,y))continue;
            b++;
            if(!active(A,1)&&!active(A,3))continue;
            assert(zero(A));
            k++;
            Gradient H{};
            histogram(U,x,y,&H);
            histogram(V,x,y,&H,-1);
            if(!compatible(G,H,x,r)||!compatible(G,H,y,s))continue;
            n++;
            cout<<id<<" ";
            for(int j=0;j<5;j++)cout<<x[j];
            for(int j=0;j<5;j++)cout<<y[j];
            cout<<" "<<u<<v<<"\n";
        }
    }
    cerr<<"Profile "<<id<<" | D "<<a<<" | D0+ - D0- "<<b
        <<" | transverse "<<k<<" | first moments "<<n<<"\n";
}
int main(){
    run(0,{0,2,4,0,3,0,3});run(1,{0,2,4,0,3,2,5});
}
