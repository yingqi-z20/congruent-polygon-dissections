#pragma once
// Shared by the independent n=11 certificate checkers in this directory.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <utility>
#include <vector>

namespace {
using I = std::int64_t;
using W = __int128_t;
using std::array;
using std::vector;
using std::cin;
using std::cout;
using std::abs;
constexpr I H = I(1)<<23, U = I(1)<<29, S = I(1)<<55;
void ensure(bool b, const char* what) {
    if (!b) throw std::runtime_error(what);
}
I read(I lo,I hi) {
    I a;
    ensure(bool(cin>>a)&&lo<=a&&a<=hi,"bad integer");
    return a;
}
char tag() {
    char t;
    ensure(bool(cin>>t),"unexpected end");
    return t;
}

// Outward intervals in units of 1/S. All products below have nonnegative factors.
struct Range { I lo,hi; };
I up(W a,W b) {return I((a+b-1)/b);}
Range arc(I d) {
    Range r{0,0};
    W p=d;
    for (int j=0;;++j) {
        W b=p*(2*j+1);
        I lo=S/b, hi=up(S,b);
        if (j%2) r.lo-=hi,r.hi-=lo;
        else r.lo+=lo,r.hi+=hi;
        if (!lo) { // tail after this term has the opposite sign, magnitude < 1/S
            if (j%2) ++r.hi;
            else --r.lo;
            return r;
        }
        p*=d*d;
    }
}
Range pi() {
    auto x=arc(5),y=arc(239);
    return {16*x.lo-4*y.hi,16*x.hi-4*y.lo};
}
const Range PI=pi();
Range mul(Range a, Range b, int n=1) {
    W den=W(S)*n;
    return {I(W(a.lo)*b.lo/den),up(W(a.hi)*b.hi,den)};
}
Range cos_interval(I t,I D) { // cos(pi*t/(D H))
    t=abs(t%(2*D*H));
    t=std::min(t,2*D*H-t);
    bool flip=t>D*H/2;
    if (flip) t=D*H-t;
    Range arg{I(W(t)*PI.lo/(D*H)),up(W(t)*PI.hi,D*H)};
    Range z=mul(arg,arg),a{S,S},sum{S,S};
    for (int k=1;k<=11;++k) {
        a=mul(a,z,2*k*(2*k-1));
        if (k%2) sum.lo-=a.hi,sum.hi-=a.lo;
        else sum.lo+=a.lo,sum.hi+=a.hi;
    }
    sum.hi+=a.hi; // between the degree 22 and degree 20 Taylor polynomials
    return flip ? Range{-sum.hi,-sum.lo} : sum;
}
}
