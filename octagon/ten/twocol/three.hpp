// The finite list in 三同向倍和.md. The five slots are 0, x, w-x, y, 2w-y.
// Slot 1 stands alone. Slot loc has the exceptional sign.
#pragma once
namespace three {
using Word=array<int,5>;
using Vect=array<int,7>;
using Row=array<int,3>;
set<Row> parameters(int loc) {
    set<Row> out;
    vector<int> B;
    for(int i=0;i<5;++i)if(i!=1&&i!=loc)B.push_back(i);
    for(auto v:{pair<int,int>{1,2},{2,1},{1,3},{3,1},{3,4},{4,3}})
    for(int sign:{1,-1}) {
        int p=v.first,q=v.second*sign;
        auto add=[&](int t){if((t-q)%2==0)out.insert({p,q,t});};
        if(!loc) {
            for(int j=-2;j<=2;++j)add(p+j);
            continue;
        }
        Word P={0,p,-p,q,-q}, C={0,0,p,0,2*p}, T={0,0,0,1,-1};
        int a=P[loc]-P[1], b=C[loc]-C[1], d=T[loc]-T[1];
        // If all projected values coincide, at least one of the two
        // equality tests has a nonzero polynomial.
        Word s={},t={};
        for(int i=0;i<5;++i) {
            s[i]=a*C[i]-b*P[i];
            t[i]=a*T[i]-d*P[i];
        }
        bool checked=false;
        for(int i:{1,2}) {
            int r=s[B[0]]-s[B[i]], u=t[B[0]]-t[B[i]];
            if(!r&&!u)continue;
            checked=true;
            if(u&&r%u==0){
                int z=-r/u;
                if(s[B[1]]+z*t[B[1]]==s[B[0]]+z*t[B[0]] &&
                   s[B[2]]+z*t[B[2]]==s[B[0]]+z*t[B[0]])add(z);
            }
            break;
        }
        if(!a||!checked)abort();
        sort(B.begin(),B.end());
        do {
            for(Row r:{Row{0,1,2},Row{1,1,1},Row{1,1,2},Row{1,1,3},
                       Row{1,2,0},Row{1,3,2},Row{1,4,0}}){
                auto f=[&](Word w){return r[1]*(w[B[1]]-w[B[0]])-r[0]*(w[B[2]]-w[B[1]]);};
                if(f(P)%a)continue;
                int k=f(P)/a;
                if((k-r[2])%4)continue;
                int v=f(C)-k*b,u=f(T)-k*d;
                if(!u&&!v)abort();
                if(u&&v%u==0)add(-v/u);
            }
        } while(next_permutation(B.begin(),B.end()));
    }
    return out;
}
inline Vect gap(int i,int j) {
    Vect w={};
    for(int k=1;k<=4;k++)w[k]=(k<=i)-(k<=j);
    return w;
}
template<class Check>
bool candidates(const string& key,Check accepts,vector<array<Vect,2>>& out) {
    if(count(key.begin(),key.begin()+5,'0')!=1)return false;
    int a=int(key.find('0')),ex=-1;
    for(int i=0;i<5;i++)if(key[i+5]!=key[a+5]){
        if(ex>=0)return false;
        ex=i;
    }
    if(ex<0)return false;
    Word order={0,1,2,3,4};
    do {
        auto [k,i,j,u,v]=order;
        if(i!=a||u>v)continue;
        auto x=gap(i,k),xp=gap(j,k),y=gap(u,k),yp=gap(v,k);
        Vect w={},h={};
        auto opp=[](Vect v){for(int &s:v)s=-s;return v;};
        for(int t=1;t<=4;t++){w[t]=x[t]+xp[t];h[t]=y[t]+yp[t]-2*w[t];}
        if(!accepts(h,false)||!accepts(opp(h),false))continue;
        int loc=int(find(order.begin(),order.end(),ex)-order.begin());
        for(auto [p,q,z]:parameters(loc)){
            Vect g={};
            for(int t=1;t<=4;t++)g[t]=p*y[t]-q*x[t]-z*w[t];
            if(!accepts(g,true)&&!accepts(opp(g),true))out.push_back({g,Vect{}});
        }
        return true;
    } while(next_permutation(order.begin(),order.end()));
    return false;
}
} // namespace three
