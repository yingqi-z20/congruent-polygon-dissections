// 只用模素数的必要条件删去角度。保留下来的角度全部交给 verify_more.py。
// 需要支持 C++17，编译时可选 -O3。
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using namespace std;
using I = long long;

void check(bool ok) {
    if (!ok) throw logic_error("parameter out of range");
}
bool prime(int p) {
    for (int d = 2; d*d <= p; ++d)
        if (p % d == 0) return false;
    return p >= 2;
}
int phi(int n) {
    int value = 0;
    for (int j = 1; j <= n; ++j) value += gcd(j, n) == 1;
    return value;
}
int power(I x, int e, int p) {
    I y = 1;
    for (; e; e /= 2) {
        if (e % 2) y = y*x % p;
        x = x*x % p;
    }
    return int(y);
}
struct Mode {
    int multiplicity;
    vector<int> root, cosine;
};

void verify(int m) {
    int p = 1+(100000000/m)*m;
    while (!prime(p)) {
        p += m;
        check(p < 110000000);
    }
    // 选模 p 的本原 m 次单位根。
    int z = 0;
    for (int a = 2; !z; ++a) {
        check(a < p);
        int w = power(a, (p-1)/m, p);
        bool ok = power(w, m, p) == 1;
        for (int d = 1; d < m; ++d)
            if (m % d == 0 && power(w, d, p) == 1) ok = false;
        if (ok) z = w;
    }

    const int limit = 2*phi(m)/3;
    vector<int> divisors, units, g(m);
    vector<Mode> modes;
    for (int j = 0; j < m; ++j) {
        g[j] = gcd(j, m);
        if (g[j] == 1) units.push_back(j);
    }
    for (int d = 1; d <= m; ++d) {
        if (m % d) continue;
        divisors.push_back(d % m);
        Mode h{phi(m/d), {}, {}};
        h.root.resize(2*m+1);
        h.cosine.resize(2*m+1);
        for (int j = 0; j <= 2*m; ++j)
            h.root[j] = power(z, j*d % m, p);
        for (int j = 0; j <= 2*m; ++j)
            h.cosine[j] = h.root[j]+h.root[2*m-j];
        modes.push_back(std::move(h));
    }
    sort(modes.begin(), modes.end(), [](auto const& a, auto const& b) {
        return a.multiplicity > b.multiplicity;
    });

    for (int beta = 0; beta < 2; ++beta) {
        for (int a : divisors) {
            // 只取模 m 单位群及同向置换轨道中字典序最小者。
            vector<int> stabilizer;
            for (int u : units)
                if (u*a % m == a) stabilizer.push_back(u);
            for (int b = a; b < m; ++b) {
                if (g[b] < a) continue;
                if (!beta && a == m/3 && b == 2*m/3) continue;
                if (any_of(stabilizer.begin(), stabilizer.end(),
                           [=](int u) { return u*b % m < b; })) continue;
                int ab = gcd(g[a], b);
                for (int c = beta ? 0 : b; c < m; ++c) {
                    if (!beta) {
                        if (g[c] < a) continue;
                        // 定理 8 排除保向四份中有三份的角度两两相差 120 度。
                        if (c == 2*m/3 && (b == m/3 || a == m/3)) continue;
                        if (c == a+2*m/3 && b == a+m/3) continue;
                    }
                    if (gcd(ab, c) > 1) continue;
                    int upper = 0, remaining = m;
                    for (auto const& h : modes) {
                        remaining -= h.multiplicity;
                        const int* t = h.cosine.data()+m;
                        int det = t[a]+t[b]+t[a-b]+
                            (beta ? 1-t[c] : 3+t[c]+t[c-a]+t[c-b]);
                        if (det % p == 0) {
                            const int* x = h.root.data()+m;
                            int A = (1+x[a]+x[b]+(beta ? 0 : x[c])) % p;
                            upper += h.multiplicity*(1+(A == 0));
                        }
                        if (upper+2*remaining < limit) break;
                    }
                    if (upper < limit) continue;
                    bool first = true;
                    for (int u : units) {
                        array<int, 3> q = {u*a % m, u*b % m, u*c % m};
                        sort(q.begin(), q.begin()+3-beta);
                        if (q < array<int, 3>{a,b,c}) {
                            first = false;
                            break;
                        }
                    }
                    if (first) cout << m << ' ' << a << ' ' << b << ' '
                                    << c << ' ' << beta << '\n';
                }
            }
        }
    }
    cout << m << " done" << endl;
}

int main(int argc, char** argv) {
    check(argc == 2);
    int top = stoi(argv[1]);
    check(top >= 84 && top <= 30030 && top % 42 == 0);
    for (int m = 84; m <= top; m += 42) verify(m);
}
