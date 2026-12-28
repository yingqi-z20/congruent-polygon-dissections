// Independent enumeration for (4) in the real-offset branch. No tree search.
#include "../offset/gate.hpp"
#include "../offset/tree.hpp"
#include <random>
#include <iostream>
using namespace std;

struct State{
    int q[6],t[6],w[6],p[3];
    int combined(int i,int beta,bool reverse)const{
        int x=q[i],y=q[i+3],u=t[i],v=t[i+3];
        if(reverse){swap(x,u);swap(y,v);if(beta){swap(x,y);swap(u,v);}}
        if(x==y&&u==v)return 1<<(2*x+u);
        ck(x==u&&y==v&&x!=y);
        return x?16:32;
    }
    int mask(int i,int beta=0,bool reverse=false)const{
        if(i<6)return 1<<q[i];
        if(i<12)return 1<<w[i-6];
        return combined(i-12,beta,reverse);
    }
};

int main(){
    vector<State> all;
    int base=0;
    for(int bits=0;bits<4096;bits++){
        State s{};
        int sum[2]={};
        for(int i=0;i<6;i++){
            s.q[i]=(bits>>i)&1;s.t[i]=(bits>>(6+i))&1;
            sum[i/3]+=s.q[i];
        }
        if(sum[0]!=sum[1]||sum[0]>1)continue;
        int L[3];bool ok=true;
        for(int i=0;i<3;i++){
            L[i]=sum[0]-s.q[i]+s.t[i];
            if(L[i]>1||L[i]!=sum[1]-s.q[i+3]+s.t[i+3])ok=false;
        }
        if(!ok)continue;
        base++;
        for(int w=0;w<64;w++){
            bool good=true;
            for(int i=0;i<6;i++)s.w[i]=(w>>i)&1;
            for(int i=0;i<3;i++){
                s.p[i]=L[i]+s.w[i]+s.w[i+3];
                if(s.p[i]>1)good=false;
            }
            if(good)all.push_back(s);
        }
    }
    ck(base==20);
    int total=0;
    // Compare all 16 output masks simultaneously on each test, keeping the
    // incoming edge free just as the tree procedure does.
    for(int beta:{0,1}){
        Rules rules(beta);
        mt19937 rng(6611);
        auto verify=[&](Mask m){
            int ans[15]={};bool any=false;
            for(auto const& s:all){
                bool ok=true;
                for(int i=0;i<3;i++)if(m.p[i]!=2&&s.p[i]!=m.p[i])ok=false;
                if(!ok)continue;
                int fail=-1;
                for(int i=0;i<15;i++)if(!(s.mask(i)&m.a[i])){
                    if(fail!=-1){ok=false;break;}
                    fail=i;
                }
                if(!ok)continue;
                if(fail<0)any=true;
                for(int i=0;i<15;i++)if(fail<0||fail==i)ans[i]|=s.mask(i,beta,true);
            }
            ck(rules.infer(m,-1)==(any?3:0));
            for(int i=0;i<15;i++){
                Mask q=m;q.a[i]=i<12?3:63;
                ck(rules.infer(q,i)==ans[i]);
            }
            total+=16;
        };
        for(int p=0;p<27;p++){
            Mask m;
            for(int i=0,u=p;i<3;i++,u/=3)m.p[i]=u%3;
            for(int i=0;i<15;i++)for(int k=0;k<=(i<12?3:63);k++){
                Mask q=m;q.a[i]=k;verify(q);
            }
        }
        for(auto const& s:all){
            Mask m;
            for(int i=0;i<15;i++)m.a[i]=s.mask(i);
            for(int i=0;i<3;i++)m.p[i]=s.p[i];
            verify(m);
        }
        for(int j=0;j<10000;j++){
            Mask m;
            for(int i=0;i<15;i++)if(rng()%2)m.a[i]=1+rng()%(i<12?3:63);
            for(int i=0;i<3;i++)m.p[i]=rng()%3;
            verify(m);
        }
    }
    cout<<"offset states="<<base<<" with_w="<<all.size()<<" mask_comparisons="<<total<<'\n';
}
