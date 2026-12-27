// Exact finite calculation for 奇数边形六等分的反射必要性.md.
// c++ -std=c++17 -O3 verify_direct6.cpp -o direct6 && ./direct6
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#ifdef NDEBUG
#error "This verification requires assertions"
#endif
using namespace std;

constexpr int q = 61, p = 367;
constexpr array<int, 6> base = {6, 12, 18, 24, 5, 25};
using Vec = array<int, 6>;

int power(int a, int n, int field) {
    int r = 1;
    for (int i = 0; i < n; ++i) r = (r * a) % field;
    return r;
}
bool prime(int n) {
    for (int i = 2; i * i <= n; ++i) if (n % i == 0) return false;
    return n > 1;
}
array<int, p> inverse;

// Forward elimination. Entries below earlier pivots need never be read again.
template<int m>
int matrix_rank(int (&M)[m][m]) {
    int r = 0;
    for (int j = 0; j < m; ++j) {
        int k = r;
        while (k < m && M[k][j] == 0) ++k;
        if (k == m) continue;
        if (k != r) swap(M[r], M[k]);
        const int a = inverse[M[r][j]];
        for (int i = r+1; i < m; ++i) {
            if (!M[i][j]) continue;
            int factor = p - a * M[i][j] % p;
            for (int h = j+1; h < m; ++h)
                M[i][h] = (M[i][h] + factor * M[r][h]) % p;
        }
        ++r;
    }
    return r;
}

template<int m>
void verify() {
    const int root = m == 30 ? 4 : 2;
    for (int j = 1; j <= m; ++j)
        assert((power(root, j, q) == 1) == (j == m));
    const int g = power(6, 6, p);
    assert(g != 1 && power(g, q, p) == 1);
    int coef[m][q];
    for (int j = 0; j < m; ++j)
        for (int a = 0; a < q; ++a)
            coef[j][a] = power(g, power(root, j, q) * a % q, p);

    array<int, m+1> count{};
    int masks = 0, survivors = 0;
    for (int mask = 0; mask < (m == 60 ? 32 : 1); ++mask) {
        Vec b = base;
        for (int i = 0; i < 5; ++i) b[i] += 30 * ((mask >> i) & 1);
        int divisor = m;
        for (int k : b) divisor = gcd(divisor, k - b[0]);
        if (divisor != 1) continue;
        ++masks;
        int tested = 0;
        for (int first = 0; first < 4; ++first) {
            int choices = 1;
            for (int i = first+1; i < 4; ++i) choices *= q;
            for (int k = 0; k < choices; ++k) {
                Vec t{};
                t[first] = 1;
                int h = k;
                for (int i = first+1; i < 4; ++i) {
                    t[i] = h % q;
                    h /= q;
                }
                int M[m][m]{};
                for (int j = 0; j < m; ++j)
                    for (int i = 0; i < 6; ++i)
                        M[j][(j+b[i]) % m] = coef[j][t[i]];
                const int rank = matrix_rank(M);
                ++count[rank];
                ++tested;
                if (rank > (m == 30 ? 26 : 52)) continue;
                ++survivors;
                assert(m == 30 && t == Vec({1, 10, 30, 27, 0, 0}));

                int a = accumulate(t.begin(), t.end(), 0) * power(6, q-2, q) % q;
                array<int, 4> intercept{};
                for (int i = 0; i < 4; ++i)
                    intercept[i] = (t[i] + q - a) * power(root, m-b[i], q) % q;
                assert((intercept == array<int, 4>{35, 4, 48, 19}));
                sort(intercept.begin(), intercept.end());
                assert(adjacent_find(intercept.begin(), intercept.end()) == intercept.end());
            }
        }
        assert(tested == 230764);
    }
    assert(masks == (m == 30 ? 1 : 32));
    assert(survivors == (m == 30 ? 1 : 0));
    cout << "m=" << m << " masks=" << masks << " checked=" << masks * 230764 << '\n';
    for (int i = 0; i <= m; ++i)
        if (count[i]) cout << "  rank " << i << " count " << count[i] << '\n';
    cout << "  compatible with rank and intercept constraints = 0" << endl;
}
int main() {
    assert(prime(q) && prime(p));
    for (int i = 1; i < p; ++i) {
        inverse[i] = power(i, p-2, p);
        assert(inverse[i]*i % p == 1);
    }
    verify<30>();
    verify<60>();
}
