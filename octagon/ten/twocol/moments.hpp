// Necessary character test from ../横移一阶矩.md.
// Keep (2 Re, 2 Im) in the basis (1, sqrt(3)).
#pragma once
namespace moments {
using Word=array<int,5>;
struct Value {
    int r=0,s=0,t=0,u=0;
    void add(int phase, int coeff) {
        static const int cos2[12][2]={
            {2,0},{0,1},{1,0},{0,0},{-1,0},{0,-1},
            {-2,0},{0,-1},{-1,0},{0,0},{1,0},{0,1}};
        int a=(phase%12+12)%12;
        int b=(a+9)%12;
        r+=coeff*cos2[a][0];s+=coeff*cos2[a][1];
        t+=coeff*cos2[b][0];u+=coeff*cos2[b][1];
    }
    bool zero()const{return !r && !s && !t && !u;}
    bool orthogonal(const Value &v)const{
        return r*v.r+3*s*v.s+t*v.t+3*u*v.u==0
            && r*v.s+s*v.r+t*v.u+u*v.t==0;
    }
};
inline bool fails(const string& key,const Word& I,const Word& phases) {
    Value F,W,N,T;
    for(int j=0;j<5;++j) F.add(phases[j],1);
    if(!F.zero())return false;
    for(int j=0;j<5;++j) {
        int n=key[I[j]]-'0', e=key[5+I[j]]=='+'?1:-1;
        W.add(phases[j],e);
        N.add(phases[j],n);
        T.add(phases[j],n*e);
    }
    return N.zero() || (W.zero()?!T.zero():W.orthogonal(N));
}

inline bool fixedFails(const string& key,const Word& I,const array<array<int,2>,5>& A){
    for(int a=0;a<12;++a)for(int b=0;b<12;++b){
        Word v{};
        for(int j=0;j<5;++j)v[j]=a*A[j][0]+b*A[j][1];
        if(fails(key,I,v))return true;
    }
    return false;
}

// A row (a,b,mask) retains the possible residues of q in a*x+b*y=q*w.
// x, y and w generate the shift group, and this is their primitive relation.
using Row=array<int,3>;
inline vector<Row> choices(const string& key,const Word& I,int rho,int px,int py,int pw) {
    vector<Row> bad;
    for(int w=0;w<12;++w)for(int x=0;x<12;++x)for(int y=0;y<12;++y)
        if(fails(key,I,{0,x,w-x,y,rho*w-y}))bad.push_back({x,y,w});
    vector<Row> good;
    for(auto e:{pair<int,int>{1,2},{2,1},{1,3},{3,1},{3,4},{4,3}})
        for(int sign:{-1,1}) {
            int a=e.first,b=sign*e.second,mask=0;
            for(int q=0;q<12;++q){
                if((a*px+b*py-q*pw)%2)continue;
                bool ok=true;
                for(auto [x,y,w]:bad)if((a*x+b*y-q*w)%12==0){ok=false;break;}
                if(ok)mask|=1<<q;
            }
            if(mask) good.push_back({a,b,mask});
        }
    return good;
}
} // namespace moments
