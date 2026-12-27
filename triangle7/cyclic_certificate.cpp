// A finite arithmetic certificate for the nonsingular C6 cases.
// See cyclic.md for the reduction, coordinate conventions and the meaning
// of each test. Build: c++ -std=c++17 -O2 cyclic_certificate.cpp -o cyclic
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <functional>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;
namespace {
using V=array<int,5>;
using Counts=array<int,6>;
using Profile=array<int,7>;
using Matrix=vector<vector<int>>;
void verify(bool cond,int line){if(!cond)throw logic_error("certificate check failed at line "+to_string(line));}
#define require(...) verify((__VA_ARGS__),__LINE__)
int mod(int x,int p=37){int r=x%p;return r<0?r+p:r;}
int powmod(int x,int k,int p){int y=1;for(int i=0;i<k;i++)y=y*x%p;return y;}
int valuation(int t){require(t!=0);int v=0;while(t%7==0){t/=7;v++;}return v;}
int norm(int x,int y,int z){return x*x+y*y+z*z-x*y-x*z-y*z;}
Counts canonical(Counts a){
    Counts best{};
    for(int h=0;h<6;h++)for(int s:{1,-1}){
        Counts b{};for(int j=0;j<6;j++)b[j]=a[mod(h+s*j,6)];best=max(best,b);
    }
    return best;
}
Counts tally(Profile p){Counts x{};for(int d:p)x[d]++;return x;}
const Profile chosen[]={
    {0,3,0,3,2,2,1}, {0,3,0,0,2,5,1}, {0,2,0,0,0,5,1}
};
void classify(){
    int all=0,up=0,small=0,singular=0,parallel=0,remain=0;
    set<Counts> check,exceptions;
    Counts a{};
    function<void(int,int)> rec=[&](int i,int s){
        if(i<5){for(int t=0;t<=s;t++){a[i]=t;rec(i+1,s-t);}return;}
        a[i]=s;all++;
        int d=a[0]+a[2]+a[4]-a[1]-a[3]-a[5];
        int A=norm(a[0]+a[3],a[2]+a[5],a[4]+a[1]);
        int B=norm(a[0]-a[3],a[2]-a[5],a[4]-a[1]);
        int D=7*d*A*B;
        if(d==7||d==-7){up++;return;}
        if(!D){singular++;exceptions.insert(canonical(a));return;}
        if(valuation(D)<3){small++;return;}
        if(A==49){parallel++;return;}
        remain++;check.insert(canonical(a));
    };
    rec(0,7);
    set<Counts> goal;for(auto&p:chosen)goal.insert(canonical(tally(p)));
    require(check==goal&&all==792);
    require(exceptions==set<Counts>{
        canonical({2,0,2,1,1,1}),canonical({3,0,1,2,1,0})});
    cout<<"profiles="<<all<<", same sign="<<up<<", v7<3="<<small<<", singular="<<singular
        <<", parallel="<<parallel<<", remaining="<<remain<<" ("<<check.size()<<" classes)\n";
}
// Basis of the nullspace of a matrix over F_37.
Matrix kernel(Matrix a){
    const int h=int(a.size()),w=int(a[0].size());
    vector<int> piv;int r=0;
    for(int j=0;j<w&&r<h;j++){
        int b=r;while(b<h&&!a[b][j])b++;if(b==h)continue;
        swap(a[r],a[b]);piv.push_back(j);
        int f=powmod(a[r][j],35,37);
        for(int i=j;i<w;i++)a[r][i]=mod(a[r][i]*f);
        for(int i=0;i<h;i++)if(i!=r&&a[i][j]){
            int q=a[i][j];
            for(int t=j;t<w;t++)a[i][t]=mod(a[i][t]-q*a[r][t]);
        }
        r++;
    }
    Matrix out;
    for(int j=0;j<w;j++)if(find(piv.begin(),piv.end(),j)==piv.end()){
        vector<int> v(w);v[j]=1;
        for(int b=0;b<r;b++)v[piv[b]]=mod(-a[b][j]);
        out.push_back(v);
    }
    return out;
}
int dot(const V&x,const V&y){int s=0;for(int i=0;i<5;i++)s+=x[i]*y[i];return s;}
int dot37(const V&x,const vector<int>&y){int s=0;for(int i=0;i<5;i++)s+=x[i]*y[i];return s%37;}
vector<V> vectors7(){
    vector<V> v{V{}};
    for(int i=0;i<5;i++){
        V x{};x[i]=1;
        function<void(int)> rec=[&](int t){
            if(t==5){v.push_back(x);return;}
            for(int r=0;r<7;r++){x[t]=r;rec(t+1);}
        };rec(i+1);
    }
    require(v.size()==2802);return v;
}
struct Term{
    V x{},y{},z{};
    int coeff=0;
};
struct Row{
    V residues{};
    vector<uint8_t> bins;
    bool flat=false,zero=false;
};
struct Check {
    int total=0,flat=0,zero=0,nontrivial=0;
    vector<Term> terms;
    // Expand det M. The first two shifts are normalized to zero.
    void expand(Profile p){
        require(p[0]!=p[1]);
        function<void(int,int,Term)> rec=[&](int h,int mask,Term t){
            if(h==6){terms.push_back(t);total+=t.coeff;return;}
            for(int i=0;i<7;i++){
                int col=(h+p[i])%6;if((mask>>col)&1)continue;
                Term u=t;
                if(i>=2){
                    u.x[i-2]+=powmod(3,h,7);
                    u.y[i-2]+=powmod(5,h,7);
                    u.z[i-2]+=powmod(11,h,37);
                }
                for(int j=col+1;j<6;j++)if((mask>>j)&1)u.coeff*=-1;
                rec(h+1,mask|(1<<col),u);
            }
        };
        Term one;one.coeff=1;rec(0,0,one);
        require(total==343||total==3087);
    }
    vector<Row> rows(bool first){
        vector<Row> out;
        for(V a:vectors7()){
            Row r;r.residues=a;
            int n=0;
            for(auto&t:terms){
                int j=dot(first?t.x:t.y,a)%7;r.bins.push_back(uint8_t(j));
                if(!j)n+=t.coeff;
            }
            // Necessary one-dimensional marginals of the two histograms.
            r.flat=n==total/7;r.zero=(n%343==0);
            if(r.flat||r.zero)out.push_back(std::move(r));
        }
        return out;
    }
    // A nonzero vector over Q(omega) must also yield a projective point
    // over F_37 after rescaling and reduction at omega -> 11.
    void higher(const vector<uint8_t>& cls){
        Matrix first(49,vector<int>(5));
        for(size_t i=0;i<terms.size();i++)for(int j=0;j<5;j++)
            first[cls[i]][j]=mod(first[cls[i]][j]+terms[i].coeff*terms[i].z[j]);
        auto basis=kernel(first);int dim=int(basis.size());
        if(!dim)return;
        nontrivial++;
        Matrix second(49,vector<int>(dim*dim));
        for(size_t i=0;i<terms.size();i++){
            int f[5]{};
            for(int j=0;j<dim;j++)f[j]=dot37(terms[i].z,basis[j]);
            for(int j=0;j<dim;j++)for(int k=0;k<dim;k++)
                second[cls[i]][j*dim+k]+=terms[i].coeff*f[j]*f[k];
        }
        // lambda has both components nonzero. Slopes of lambda, omega*lambda,
        // omega^2*lambda form one of the two cosets of {1,2,4}.
        for(int scale:{1,3}){
            Matrix tests;
            for(int l=0;l<8;l++){
                int a=(l==7?0:1),b=(l==7?1:l);
                if((a+b*scale)%7==0||(a+2*b*scale)%7==0||(a+4*b*scale)%7==0)continue;
                Matrix e(7,vector<int>(dim*dim));
                for(int u=0;u<49;u++){
                    int j=(a*(u/7)+b*(u%7))%7;
                    for(int s=0;s<dim*dim;s++)e[j][s]=mod(e[j][s]+second[u][s]);
                }
                tests.insert(tests.end(),e.begin(),e.end());
            }
            require(tests.size()==35);
            vector<int> v(dim);
            function<void(int)> rec=[&](int i){
                if(i==dim){
                    for(auto&f:tests){
                        int y=0;for(int j=0;j<dim;j++)for(int k=0;k<dim;k++)
                            y+=f[j*dim+k]*v[j]*v[k];
                        if(y%37)return;
                    }
                    throw logic_error("projective point left over");
                }
                for(int r=0;r<37;r++){v[i]=r;rec(i+1);}
            };
            for(int j=0;j<dim;j++){fill(v.begin(),v.end(),0);v[j]=1;rec(j+1);}
        }
    }
    void run(Profile p){
        expand(p);
        auto X=rows(true),Y=rows(false);
        vector<uint8_t> cls(terms.size());
        for(auto&x:X)for(auto&y:Y){
            bool f=x.flat&&y.flat,d=x.zero&&y.zero;
            if(!f&&!d)continue;
            int hist[49]{};
            for(size_t i=0;i<terms.size();i++){
                cls[i]=uint8_t(7*x.bins[i]+y.bins[i]);
                hist[cls[i]]+=terms[i].coeff;
            }
            for(int s:hist){f=f&&(s==total/49);d=d&&(s%343==0);}
            if(d){require(x.residues==V{}&&y.residues==V{});zero++;}
            if(f){flat++;higher(cls);}
        }
        require(zero==1);
        cout<<"D(1)="<<total<<", expanded terms="<<terms.size()<<", divisible="<<zero
            <<", uniform="<<flat<<", nonzero gradient kernel="<<nontrivial
            <<", surviving projective points=0\n";
    }
};
}
int main(){
    classify();
    for(auto p:chosen){Check check;check.run(p);}
}
