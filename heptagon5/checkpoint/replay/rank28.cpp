// Supplemental arithmetic audit. Not a proof input. No Lean or search code is linked.
// From checkpoint/replay/ use: c++ -O2 -std=c++17 rank28.cpp -o /tmp/hepta-rank28
// The first calculation forms the whole matrix from the five placements.
// The second propagates two initial vectors, solving for the two new values
// by division. Compare exact nullities for every six-tuple, including zero.
#include <array>
#include <iostream>
#include <stdexcept>
#include <utility>

namespace {
constexpr int p = 29, n = 4 * 7 * 2;
using Vec = std::array<int, 6>;
using Row = std::array<int, n>;
using Mat = std::array<Row, n>;
int mod(int x) { return (x % p + p) % p; }
int rt(int exponent) {
    int a = 1;
    for (int k = (exponent % 7 + 7) % 7; k > 0; --k) a = a * 7 % p;
    return a;
}
int inverse(int x) {
    for (int i = 1; i < p; ++i) if (mod(x * i) == 1) return i;
    throw std::logic_error("division by zero");
}
int rank(Mat &m) {
    int r = 0;
    for (int c = 0; c < n; ++c) {
        int k = r;
        while (k < n && m[k][c] == 0) ++k;
        if (k == n) continue;
        std::swap(m[k], m[r]);
        const int scale = inverse(m[r][c]);
        for (int j = c; j < n; ++j) m[r][j] = m[r][j] * scale % p;
        for (int i = r + 1; i < n; ++i) {
            int a = m[i][c];
            if (a == 0) continue;
            for (int j = c; j < n; ++j) m[i][j] = mod(m[i][j] - a * m[r][j]);
        }
        ++r;
    }
    return r;
}
// Views d^j r^t S^s. Right multiply by each linear part, sending its
// translation through the view first. The sevenfold rotation fixes both
// projected coordinates. This computation does not use Fourier variables.
int direct(Vec v) {
    const int a=v[0], b=v[1], c=v[2], e=v[3], f=v[4], g=v[5];
    struct Placement { int j,t,s,x,y; };
    Placement pieces[] = {{0,0,0,0,0},{0,1,0,a,b},{0,3,0,c,e},{0,0,1,f,0},{1,0,1,g,g}};
    auto idx = [](int j, int t, int s) { return ((j+4)%4 * 7 + (t+7)%7)*2 + s; };
    Mat matrix{};
    for (int j = 0; j < 4; ++j)
        for (int t = 0; t < 7; ++t)
            for (int s = 0; s < 2; ++s) {
                int sign = s == 0 ? 1 : -1;
                Row &row = matrix[idx(j,t,s)];
                for (auto u : pieces) {
                    int x = u.x, y = sign*u.y;
                    for (int r = 0; r < j; ++r) {
                        int tmp = -y;
                        y = x;
                        x = tmp;
                    }
                    int col = idx(j+sign*u.j, t+sign*u.t, s^u.s);
                    row[col] = mod(row[col]+rt(x+2*y));
                }
            }
    return n-rank(matrix);
}
// Independent expressions for the four projections. Count trace-two
// products and the exact dimension of their spaces of fixed vectors.
int proj(int j, int a, int b) {
    const int z[] = {a+2*b, 2*a-b, -a-2*b, -2*a+b};
    return z[j%4];
}
std::pair<int,int> propagation(Vec v) {
    const int a=v[0], b=v[1], c=v[2], e=v[3], f=v[4], g=v[5];
    int hits = 0, fixed = 0;
    for (int h = 0; h < 7; ++h) {
        auto walk = [&](int x, int y) {
            for (int j = 0; j < 4; ++j) {
                int A = 1 + rt(proj(j,a,b)+h) + rt(proj(j,c,e)+3*h);
                int U = 1 + rt(proj(j+1,a,-b)-h) + rt(proj(j+1,c,-e)-3*h);
                int B = rt(proj(j,f,0)), D = rt(proj(j+1,f,0)), C = rt(proj(j,g,g));
                y = mod(-(A*x+B*y)*inverse(C));
                x = mod(-(C*x+U*y)*inverse(D));
            }
            return std::pair<int,int>{x,y};
        };
        auto [xx,yx] = walk(1,0);
        auto [xy,yy] = walk(0,1);
        if (mod(xx*yy-yx*xy) != 1) throw std::logic_error("unexpected determinant");
        if (mod(xx+yy) == 2) {
            ++hits;
            fixed += (xx==1 && xy==0 && yx==0 && yy==1) ? 2 : 1;
        }
    }
    return {hits,fixed};
}
} // namespace

int main() {
    int hist[8][n+1]{}, count = 0;
    for (int i = 0; i < 7*7*7*7*7*7; ++i) {
        Vec v{};
        int z = i;
        for (int &a : v) { a = z%7; z /= 7; }
        int d = direct(v);
        auto [k,m] = propagation(v);
        if (m != d || d > 2*k || (i != 0 && k > 3)) {
            std::cerr << "discrepancy at input " << i << ": " << d << ' ' << k << ' ' << m << '\n';
            return 1;
        }
        if (i == 0) {
            std::cout << "zero tuple (excluded by the projection lemma): hits " << k
                      << ", nullity " << d << '\n';
        } else {
            ++hist[k][d];
            ++count;
        }
    }
    std::cout << "trace_two_frequencies nullity nonzero_tuples\n";
    for (int k = 0; k < 8; ++k) for (int d = 0; d <= n; ++d)
        if (hist[k][d]) std::cout << k << ' ' << d << ' ' << hist[k][d] << '\n';
    std::cout << "Direct and propagated nullities agree for all " << count+1 << " inputs.\n";
    return 0;
}
