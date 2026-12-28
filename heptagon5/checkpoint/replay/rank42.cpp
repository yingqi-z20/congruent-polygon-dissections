// Auxiliary check for (0,1,13) | (0,3). No Lean build, data files,
// generator or floating-point arithmetic are used. Build with C++17.
// Route 1 uses raw z^m S^s group elements in the 84 by 84 matrix.
// Route 2 solves for successive values directly in each of seven modes.
#include <array>
#include <iostream>
#include <stdexcept>
#include <utility>

namespace {
constexpr int prime=1009;
using Vec=std::array<int,6>;
using Pair=std::array<int,2>;
using State=std::array<int,4>;
template<std::size_t n> using Matrix=std::array<std::array<int,n>,n>;
constexpr std::array<Pair,4> choices={{{1,3},{1,0},{2,6},{1,1}}};
int mod(int v, int n=prime) { return (v%n+n)%n; }
int power(int base,int e,int n) {
    int out=1;
    for (int i=0;i<e;++i) out=(out*base)%n;
    return out;
}
int root(int e) { return power(105,mod(e,7),prime); }
void check(bool ok,const char *why) { if (!ok) throw std::runtime_error(why); }

template<std::size_t n>
int rank(Matrix<n> a) {
    int k=0;
    for (int c=0;c<int(n);++c) {
        int i=k;
        while (i<int(n) && !a[i][c]) ++i;
        if (i==int(n)) continue;
        std::swap(a[k],a[i]);
        // Use cross multiplication with the nonzero pivot.
        for (int j=k+1;j<int(n);++j) if (a[j][c]) {
            const int b=a[j][c];
            for (int l=c;l<int(n);++l) a[j][l]=mod(a[k][c]*a[j][l]-b*a[k][l]);
        }
        ++k;
    }
    return k;
}

// The five linear parts have z-exponents 0,1,13,0,3. Right multiplication
// adds or subtracts their exponents, then toggles the reflection flag.
// There is no 6-by-7 reindexing of the rows or columns in this routine.
int direct(Vec w,Pair t) {
    const int e[]={0,1,13,0,3};
    const Pair shifts[5]={{0,0},{0,0},{w[0],w[1]},{w[2],w[3]},{w[4],w[5]}};
    Matrix<84> a{};
    for (int flip=0;flip<2;++flip) {
        int u=t[0],v=t[1];
        for (int m=0;m<42;++m) {
            for (int i=0;i<5;++i) {
                const int col=42*(flip^(i>=3))+mod(m+(flip?-e[i]:e[i]),42);
                const int h=u*shifts[i][flip]+v*shifts[i][1-flip];
                int &c=a[42*flip+m][col];
                c=mod(c+root(h));
            }
            u=3*u%7;
            v=5*v%7;
        }
    }
    return 84-rank(a);
}

struct Row { int A,B,C,U,D,E; };
Row row(Vec w,Pair t,int h,int j) {
    auto coord=[=](int i,int b) {
        return t[0]*power(3,j,7)*w[i+b]+t[1]*power(5,j,7)*w[i+1-b];
    };
    return {mod(root(h)+root(coord(0,0)-h)),root(coord(2,0)),root(coord(4,0)+3*h),
            mod(root(-h)+root(coord(0,1)+h)),root(coord(2,1)),root(coord(4,1)-3*h)};
}

// Starting with X_j, X_{j+3}, Y_{j-1}, Y_{j+2}, solve the two Y equations
// and then the two X equations, using division by A. No cleared factors.
Matrix<4> discrepancy(Vec w,Pair t,int h) {
    Matrix<4> out{};
    Row l[6];
    int inv[6];
    for (int j=0;j<6;++j) {
        l[j]=row(w,t,h,j);
        inv[j]=power(l[j].A,prime-2,prime);
        check(l[j].A*inv[j]%prime==1,"zero A or bad inverse");
    }
    for (int col=0;col<4;++col) {
        State start{};
        start[col]=1;
        State v=start;
        for (int j=0;j<3;++j) {
            State next{};
            for (int i=0;i<2;++i) {
                auto r=l[j+3*i];
                next[2+i]=mod(-r.U*v[2+i]-r.D*v[i]-r.E*v[1-i]);
            }
            for (int i=0;i<2;++i) {
                auto r=l[j+3*i];
                int a=mod(-v[i]-r.B*next[i+2]-r.C*next[3-i]);
                next[i]=mod(a*inv[j+3*i]);
            }
            v=next;
        }
        for (int i=0;i<4;++i) out[i][col]=mod(v[i]-start[i^1]);
    }
    return out;
}

// Restrict to v_3 = 4v_0+5v_1+6v_2, take the three indicated combinations
// of equations, then check rank by elimination rather than a determinant.
bool passes(const Matrix<4>& a) {
    Matrix<3> b{};
    for (int i=0;i<3;++i) for (int j=0;j<3;++j) {
        int u=a[i][j]+(4+j)*a[i][3];
        int v=a[3][j]+(4+j)*a[3][3];
        b[i][j]=mod(u+(i+1)*v);
    }
    return rank(b)==3;
}

std::pair<bool,int> modes(Vec w,Pair t) {
    int total=0;
    bool ok=true;
    for (int h=0;h<7;++h) {
        auto a=discrepancy(w,t,h);
        total+=4-rank(a);
        if (!passes(a)) ok=false;
    }
    return {ok,total};
}

int leading(Vec w) {
    for (int x : w) if (x) return x;
    return 0;
}

int encode(Vec v) {
    int r=0;
    for (int x:v) r=r*7+x;
    return r;
}
Vec decode(int x) {
    Vec w{};
    for (int j=5;j>=0;--j) {w[j]=x%7;x/=7;}
    return w;
}

void scaling(Vec w,Pair t,std::array<bool,117649>& seen) {
    for (int c=1;c<=6;++c) {
        Vec input{};
        for (int j=0;j<6;++j) input[j]=c*w[j]%7;
        int key=encode(input);
        check(key>0 && !seen[key],"bad normalization");
        seen[key]=true;
        Pair projection=t;
        for (int &u:projection) u=u*power(c,5,7)%7;
        for (int j=0;j<6;++j) for (int b=0;b<2;++b)
            check((projection[b]*input[j]-t[b]*w[j])%7==0,"scale mismatch");
    }
}
} // namespace

int main() {
    for (int i=2;i*i<=prime;++i) check(prime%i!=0,"nonprime");
    check(power(105,7,prime)==1 && root(1)!=1,"bad root");
    Vec zero{};
    auto base=modes(zero,choices[0]);
    check(!base.first && base.second==direct(zero,choices[0]) && base.second>=8,"zero");
    std::cout<<"Zero input nullity "<<base.second<<" (not an admissible input).\n";
    std::array<int,4> hits{};
    std::array<int,8> nullities{};
    std::array<bool,117649> seen{};
    int count=0,total=0;
    for (int n=1;n<117649;++n) {
        Vec w=decode(n);
        if (leading(w)!=1) continue;
        bool solved=false;
        for (int j=0;j<4;++j) {
            Pair t=choices[j];
            auto test=modes(w,t);
            if (!test.first) continue;
            const int k=direct(w,t);
            check(k==test.second,"84 by 84 and return equations disagree");
            check(k>=0 && k<=7,"bad rank bound");
            if (k==7) {
                std::cout<<"Nullity seven at (";
                for (int i=0;i<6;++i) std::cout<<(i?",":"")<<w[i];
                std::cout<<") using ("<<t[0]<<","<<t[1]<<"), mode nullities";
                for (int h=0;h<7;++h) std::cout<<" "<<4-rank(discrepancy(w,t,h));
                std::cout<<"\n";
            }
            ++nullities[k];
            ++hits[j];
            ++count;
            scaling(w,t,seen);
            solved=true;
            break;
        }
        check(solved,"no common projection");
    }
    for (bool b:seen) total+=b;
    check(count==19608 && total==117648,"not exhaustive");
    std::cout<<count<<" projective inputs, "<<total<<" nonzero inputs by rescaling.\n";
    for (int j=0;j<4;++j)
        std::cout<<"First passing ("<<choices[j][0]<<","<<choices[j][1]<<") "<<hits[j]<<"\n";
    for (int i=0;i<=7;++i) std::cout<<"Nullity "<<i<<": "<<nullities[i]<<"\n";
    std::cout<<"All selected projections agree, bound 7 verified.\n";
}
