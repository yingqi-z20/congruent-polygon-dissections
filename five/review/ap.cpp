// Independently tabulate all 2h binary P variables by enforcing the two
// cyclic equations as soon as a consecutive triple has been chosen.
// The original file has no explicit return at the end of main.
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main unused_ap_main
#include "../../oddsmall/verify_prime_ap.cpp"
#undef main
#pragma GCC diagnostic pop
#include <iostream>
#include <random>
#include <functional>
using namespace std;
struct Row{
    uint64_t P,L;
};

int main(){
    mt19937 rng(3511);
    int comparisons=0,forms=0;
    for(int h=9;h<=30;h+=3)for(int beta=0;beta<=int(h%6==0);beta++){
        Pattern pat(h,1,beta);
        int P[2][32]={},L[32]={};
        auto check_at=[&](int i){
            int l=(i+h-1)%h,r=(i+1)%h;
            int a=P[0][l]+P[0][r]+P[beta][i];
            int b=P[1][l]+P[1][r]+P[1-beta][i];
            L[i]=a;
            return a<=1&&a==b;
        };
        vector<Row> tab;
        int asymmetric=0;
        function<void(int)> go=[&](int i){
            if(i==h){
                if(!check_at(h-1)||!check_at(0))return;
                Row t{};
                int flag=63;bool same=true;
                for(int k=0;k<h;k++){
                    if(L[k])t.L|=1ULL<<k;
                    if(P[0][k]!=P[1][k])same=false;
                    for(int j=0;j<2;j++){
                        int b=k+j*h;
                        if(P[j][k])t.P|=1ULL<<b;
                        flag&=P[j][k]?pat.mask[b]:~pat.mask[b];
                    }
                }
                if(!same){
                    must(t.L==(1ULL<<h)-1&&flag&&!(flag&(flag-1)));
                    asymmetric++;
                }
                tab.push_back(t);
                return;
            }
            for(int q=0;q<4;q++){
                P[0][i]=q%2;P[1][i]=q/2;
                if(i<2||check_at(i-1))go(i+1);
            }
        };
        go(0);
        must(asymmetric==6);forms++;
        for(auto t:tab){
            Pattern::Data d;
            for(int k=0;k<h;k++){
                d.req[k]=1<<((t.L>>k)&1);
                for(int j:{k,k+h}){
                    d.child[j]=1<<((t.P>>j)&1);d.child[2*h+j]=1;
                }
            }
            must(pat.can(d));comparisons++;
        }
        // Direct projection of arbitrary constraints on w and p at each site.
        for(int trial=0;trial<2000;trial++){
            Pattern::Data d;
            uint64_t pn=0,pz=0,ln=0,lz=0;
            auto draw=[&](){return rng()%8<unsigned(trial%8)?1+int(rng()%2):3;};
            for(int k=0;k<h;k++){
                d.req[k]=draw();
                for(int i:{k,k+h}){
                    d.child[i]=draw();d.child[i+2*h]=draw();
                    if(!(d.child[i]&1))pn|=1ULL<<i;
                    if(!(d.child[i]&2))pz|=1ULL<<i;
                }
                for(int l=0;l<2;l++){
                    bool ok=false;
                    for(int a=0;a<2;a++)for(int b=0;b<2;b++){
                        int y=a+b+l;
                        if(y<=1&&(d.req[k]&(1<<y))&&(d.child[k+2*h]&(1<<a))
                                &&(d.child[k+3*h]&(1<<b)))ok=true;
                    }
                    if(!ok)(l?lz:ln)|=1ULL<<k;
                }
            }
            bool good=false;
            for(auto t:tab)if(!(pn&~t.P)&&!(pz&t.P)&&!(ln&~t.L)&&!(lz&t.L)){
                good=true;break;
            }
            must(good==pat.can(d));comparisons++;
        }
        cout<<"ap h="<<h<<" beta="<<beta<<" rows="<<tab.size()<<" asym="<<asymmetric<<'\n';
    }
    cout<<"ap forms="<<forms<<" comparisons="<<comparisons<<'\n';
}
