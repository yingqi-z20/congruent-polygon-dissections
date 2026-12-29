#pragma once
#include "core.hpp"
#include <string>
constexpr int N0=401;

inline Seed readseed(istream& in) {
    Seed s;
    check(bool(in>>s.angle>>s.depth>>s.phase>>s.levels>>s.width));
    s.validate();
    return s;
}
template<class V>
void cover(istream& in,const Box& b,int h,V& visit) {
    check(h<=48);
    string op;
    check(bool(in>>op));
    if(op=="S") {
        Seed s=readseed(in);
        visit(b,s);
    } else {
        check(op=="0"||op=="1");
        auto [l,r]=b.halves(op=="1");
        cover(in,l,h+1,visit);
        cover(in,r,h+1,visit);
    }
}
// The four charts contain 36 groups of 10 complete degrees each.
template<class V>
void atlas(istream& in,V visit) {
    int serial=0;
    for(int chart:{0,1})for(int kind:{2,4}) {
        Logic g(kind);
        for(int start=0;start<360;start+=10) {
            int n,k,j,l,r;
            check(bool(in>>n>>k>>j>>l>>r));
            check(n==N0&&k==kind&&j==chart&&l==start&&r==start+10);
            auto one=[&](const Box& b,Seed s){visit(++serial,kind,g,b,s);};
            for(int i=l;i<r;i++)
                cover(in,{i*F,(i+1)*F,chart?0:CUT,2*U,chart},0,one);
        }
    }
    string extra;
    check(!(in>>extra)&&in.eof());
}
