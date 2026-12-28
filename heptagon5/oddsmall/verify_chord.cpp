// 定理 26，亦供定理 27 的特例使用。角度闭盒和三维凸多面体的精确整数验证。
// 需要 C++17 及有符号 __int128。不使用浮点数。
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <stdexcept>
#include <unordered_map>
#include <vector>

using namespace std;
using I = int64_t;
using W = __int128_t;
constexpr I U = I(1)<<22, K = I(69)<<26, T = 7*K/2;

void check(bool ok) {
    if (!ok) throw logic_error("check failed");
}

// 角度 j 的单位为 pi/(7K)，返回 U 倍余弦值，误差小于 2。
I cs(I j) {
    j %= 14*K;
    if (j < 0) j += 14*K;
    if (j > 7*K) j = 14*K-j;
    if (j > T) return -cs(7*K-j);
    static unordered_map<I,I> cache;
    auto pos = cache.find(j);
    if (pos != cache.end()) return pos->second;
    constexpr I M = I(1)<<39;
    I y = I(W(3141592653589793LL)*j*M/(W(7000000000000000LL)*K));
    I z = I(W(y)*y/M);
    I s = M, c = M;
    for (int k=1; k<=10; ++k) {
        c = I(W(c)*z/(W(M)*(2*k-1)*(2*k)));
        s += k%2 ? -c : c;
    }
    return cache[j] = s/(M/U);
}
I sn(I j) { return cs(T-j); }
I mul(I x, I y) { return I(W(x)*y/U); }
I slack(I r) {
    check(r>=0);
    return 64 + I((W(r)*U+K-1)/K);
}

// 约束为 ax+by+cz <= p。全体参数系数共用尺度 U。
struct Plane {
    I a,b,c,p;
    void guard() const {
        for (auto v : {a,b,c,p}) check(-32*U<=v && v<=32*U);
    }
};
using V3 = array<I,3>;
W det(V3 a,V3 b,V3 c) {
    return W(a[0])*(W(b[1])*c[2]-W(b[2])*c[1])
         + W(a[1])*(W(b[2])*c[0]-W(b[0])*c[2])
         + W(a[2])*(W(b[0])*c[1]-W(b[1])*c[0]);
}

struct Vertex {
    W x,y,z,h;
    int i,j,k;
    W eval(Plane f) const { return x*f.a+y*f.b+z*f.c-h*f.p; }
};
struct Poly {
    vector<Plane> planes;
    vector<Vertex> v;
    Vertex cross(int i,int j,int k) const {
        auto a=planes[i], b=planes[j], c=planes[k];
        V3 x{a.a,b.a,c.a}, y{a.b,b.b,c.b}, z{a.c,b.c,c.c}, p{a.p,b.p,c.p};
        W h=det(x,y,z);
        check(h!=0);
        int s=h<0?-1:1;
        return {s*det(p,y,z),s*det(x,p,z),s*det(x,y,p),s*h,i,j,k};
    }
    Poly() {
        planes={{-1,0,0,2},{1,0,0,2},{0,-1,0,2},{0,1,0,2},
                {0,0,-1,0},{0,0,1,1}};
        for (int i=0;i<2;i++) for (int j=2;j<4;j++) for (int k=4;k<6;k++)
            v.push_back(cross(i,j,k));
    }
    bool clip(Plane f) {
        // 只向外放松；避开当前顶点后，各顶点始终恰有三个关联面。
        for (;;) {
            f.guard();
            bool low=false,high=false,zero=false;
            for (const auto& p:v) {
                auto t=p.eval(f);
                low|=t<0; high|=t>0; zero|=t==0;
            }
            if (!high) return true;
            if (!low && !zero) return false;
            if (!zero) break;
            ++f.p;
        }
        vector<Vertex> out;
        int k=int(planes.size());
        planes.push_back(f);
        for (const auto& p:v) if (p.eval(f)<0) {
            out.push_back(p);
            for (const auto& q:v) if (q.eval(f)>0) {
                int shared[3],n=0;
                for (int l : {p.i,p.j,p.k})
                    if (l==q.i || l==q.j || l==q.k) shared[n++]=l;
                if (n==2) out.push_back(cross(shared[0],shared[1],k));
            }
        }
        check(!out.empty());
        v.swap(out);
        return true;
    }
};

struct Ang {
    I m,r;
    Ang operator-() const { return {-m,r}; }
    Ang operator+(Ang b) const { return {m+b.m,r+b.r}; }
    Ang operator-(Ang b) const { return *this+(-b); }
    Ang half() const {
        check(m%2==0 && r%2==0);
        return {m/2,r/2};
    }
};

struct Box {
    // d,p,q 的实值分别在 [lo[i]/K,hi[i]/K]。一个单位代表 1/7 周。
    I lo[3],hi[3];
    Ang angle(int i) const {
        return Ang{lo[i]+hi[i],hi[i]-lo[i]}.half();
    }
    bool trim(int m,bool large) {
        for (int j=0;j<3;j++) {
            if (large) lo[2]=max(lo[2],K);
            lo[0]=max({lo[0],lo[1],-hi[1]});
            hi[0]=min({hi[0],m*K-lo[2],m*K+hi[2]});
            lo[1]=max(lo[1],-hi[0]); hi[1]=min(hi[1],hi[0]);
            lo[2]=max(lo[2],lo[0]-m*K); hi[2]=min(hi[2],m*K-lo[0]);
        }
        for (int i=0;i<3;i++) if (lo[i]>hi[i]) return false;
        return true;
    }
};

struct View {
    int m,half;
    I H=cs(K),S,D,minor;
    Ang d,p,q,a,b,A,B,t;
    View(const Box& box,int mm,int special=0):m(mm),half(special) {
        S=sn(m*K); D=cs(m*K);
        if (half) {
            check(m==2 && (half==1 || half==-1));
            Ang u=box.angle(0),turn{T,0};
            a=half==1?u:u-turn;
            b=half==1?u-turn:u;
            t=box.angle(1);
            d=a+b; p=half==1?turn:-turn;
            A=t+a; B=b-t; q=t+t+p;
            minor=box.hi[0];
            return;
        }
        d=box.angle(0); p=box.angle(1); q=box.angle(2);
        a=(d+p).half(); b=(d-p).half();
        A=(d+q).half(); B=(d-q).half();
        t=(q-p).half();
        I tmp=box.hi[0]-max({I(0),box.lo[1],-box.hi[1]});
        check(tmp>=0 && tmp%2==0 && tmp<=2*K);
        minor=tmp/2;
    }
    // -z + R_s w 属于母图。w=v+i*sign*S，或 sign=0 时为 v+1-D。
    bool Y(Poly& P,int sign,Ang s) const {
        I e=slack(2*s.r);
        for (int j=0;j<7;j++) {
            I n=(2*j+1)*K,l=n-2*s.m;
            I offset=sign?sign*mul(S,sn(l)):mul(U-D,cs(l));
            if (!P.clip({cs(l),sn(l),-cs(n),H+e-offset})) return false;
        }
        return true;
    }
    // 在 X 的一个端点选取正列或负列时，检验这一列给出的四个位置。
    bool mark(Poly& P,int sign,int side,Ang ell,bool rev) const {
        Ang r=rev?p-q-ell:ell;
        I e=slack(2*r.r);
        int eps=rev?-1:1;
        for (int j=0;j<7;j++) {
            I n=(2*j+1-m)*K,l=n-2*r.m;
            if (!P.clip({cs(l)-cs(n),eps*sn(l)-sn(n),0,
                         H+e-mul(D,cs(n))-eps*sign*mul(S,sn(l))})) return false;
        }
        if (!rev) {
            // 除去弦长中严格为正的因子后，另检验原端点处的两个切角约束。
            for (int j : {-1,1}) {
                I l=(sign*m+j)*K-ell.m-side*T;
                if (!P.clip({cs(l),sn(l),0,slack(ell.r)-sign*mul(S,sn(l))}))
                    return false;
            }
        }
        return Y(P,sign,t+ell) && Y(P,sign,t+ell+(rev?-a:a))
             && Y(P,sign,t+ell+(rev?b:-b));
    }
    bool start(Poly& P) const {
        if (!P.clip({0,0, U,H+64}) ||
            !P.clip({0,0,-sn(2*K-minor),64-sn(K-minor)})) return false;
        for (int sign : {-1,1}) {
            if (!Y(P,sign,A) || !Y(P,sign,-B) || !Y(P,sign,t)) return false;
            Ang r=sign>0?-A:B;
            for (int j=3;j>=m+1;j--) {
                // Y 中的母图顶点反拉后，也须满足 X 的所有边约束。
                for (int k=0;k<7;k++) {
                    I n=(2*k+1-m)*K,l=n-2*r.m;
                    for (int h=half?-1:1;h<=1;h+=2) {
                        if (!P.clip({-cs(n),-sn(n),h*cs(l),
                              H+slack(2*r.r)-mul(D,cs(n))-h*cs(l-2*sign*j*K)}))
                            return false;
                    }
                }
            }
        }
        return m!=2 || (Y(P,0,A) && Y(P,0,-B) && Y(P,0,t));
    }
    bool choice(Poly& P,int sign,int k) const {
        if (k==3) return mark(P,sign,0,p,true);
        if (k==0 || k==1) if (!mark(P,sign,0,d+p,true)) return false;
        if (k==0 || k==2) if (!mark(P,sign,0,p-d,true)) return false;
        if (k==1) if (!mark(P,sign,half?half:-1,-b,false)) return false;
        if (k==2) if (!mark(P,sign,half?half:1,a,false)) return false;
        return true;
    }
    bool possible(bool large) const {
        Poly P;
        if (!start(P)) return false;
        for (int i=large?3:0;i<=((large||half)?3:2);i++) {
            Poly Q=P;
            if (!choice(Q,1,i)) continue;
            for (int j=large?3:0;j<=3;j++) {
                Poly R=Q;
                if (choice(R,-1,j)) return true;
            }
        }
        return false;
    }
};

#ifndef CHORD_LIBRARY
struct Test {
    int m;
    bool large;
    I calls=0,leaves=0;
    int depth=0;
    void solve(Box box,int step=0) {
        if (!box.trim(m,large)) return;
        calls++;
        if (!View(box,m).possible(large)) {
            ++leaves;
            depth=max(depth,step);
            return;
        }
        check(step<22);
        int j=0;
        for (int l=1;l<3;l++) if (box.angle(l).r>box.angle(j).r) j=l;
        Box next=box;
        next.hi[j]=box.lo[j]=box.angle(j).m;
        solve(next,step+1);
        solve(box,step+1);
    }
    void run() {
        solve(Box{{2*K/3,-2*K,-2*K},{40*K/23,2*K,2*K}});
        printf("m=%d both=%d nodes=%lld leaves=%lld maxdepth=%d\n",
            m,int(large),(long long)calls,(long long)leaves,depth);
    }
};

int main() {
    Test{1,false}.run();
    Test{2,false}.run();
    Test{2,true}.run();
}
#endif
