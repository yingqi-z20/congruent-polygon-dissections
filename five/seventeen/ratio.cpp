#include "project.hpp"
#include <iostream>
struct Ratio {
    struct Frac {
        int n, d;
        bool operator<(Frac a) const { return n * a.d < d * a.n; }
    };
    int R, J, A, B, T;
    Logic base;
    int peak = 0, attempts = 0, points = 0, intervals = 0, split = 0;
    Ratio(int r, int j, int a, int b, int t) : R(r), J(j), A(a), B(b), T(t), base(R) {}
    // A sample represents a ray in the plane of the two errors.
    // For that ray, cuts in t are ordered by the signed linear errors.
    bool test(Logic &g, int a, int b) {
        g.maxsteps = 60000;
        vector<int> kind(g.cn, 0), threshold(g.cn, 0);
        set<int> vals = {-100000};
        for (int u = 0; u < g.cn; u++) {
            auto [i, k] = g.xy[u / 2];
            int e = (u % 2 ? -1 : 1), w = mod(e * (2 * i * A - 2 * k * B - J) - T + 17, 34) - 17;
            if (abs(w) < 7) {
                kind[u] = -1;
                continue;
            }
            for (int row : g.cols[u]) {
                auto [x, y] = g.xy[row / 2];
                int l = mod(x * A - y * B + 8, 17) - 8, v = x * a - y * b;
                if ((!l && ((x - y) % 6 || v)) || (!J && abs(l) == 1 && l * v < 0) ||
                    (J && (l == 1 || (l == 2 && v < 0)))) {
                    kind[u] = -1;
                    break;
                }
            }
            if (kind[u] < 0)
                continue;
            if (abs(w) == 7) {
                threshold[u] = e * (i * a - k * b);
                kind[u] = w > 0 ? 1 : 2;
                ck(abs(threshold[u]) < 100000);
                vals.insert(threshold[u]);
            }
        }
        vector<int> cuts(vals.begin(), vals.end());
        // A node may combine many consecutive intervals of t. If propagation
        // cannot rule out their union (including when it times out), bisect.
        auto check = [&](auto &&self, int l, int r) -> bool {
            bool possible = g.run([&](int u) {
                return !kind[u] || (kind[u] == 1 && cuts[l] < threshold[u]) ||
                       (kind[u] == 2 && cuts[r] >= threshold[u]);
            });
            peak = max(peak, g.visits);
            attempts++;
            if (!possible)
                return true;
            if (l == r) {
                cerr << "open " << J << " " << A << " " << B << " " << T << " " << a << " " << b << " "
                     << cuts[l] << " v " << g.visits << endl;

                return false;
            }
            split += g.visits > g.maxsteps;
            int m = (l + r) / 2;
            return self(self, l, m) && self(self, m + 1, r);
        };
        return check(check, 0, int(cuts.size()) - 1);
    }
    void run() {
        // Contains every crossing of two thresholds, and every zero of
        // a row error. Use each exact point and each intervening open arc.
        set<Frac> slopes;
        for (int d = 1; d <= 4 * (R + 2); d++)
            for (int n = 0; n <= d; n++)
                if (gcd(n, d) == 1)
                    slopes.insert({n, d});
        for (int sa : {-1, 1})
            for (int sb : {-1, 1}) {

                if (!J && B == 4 && (sa < 0 || sb < 0))
                    continue;
                if (!J && B == 6 && (sa > 0 || sb > 0))
                    continue;

                Frac last{0, 1};
                for (auto p : slopes) {
                    if (!p.n)
                        continue;
                    Frac mid{last.n + p.n, last.d + p.d};
                    last = p;
                    for (auto sample : {mid, p}) {
                        bool exact = sample.n == p.n && sample.d == p.d;
                        if (sample.n == sample.d)
                            continue;
                        int a = sample.n * sa, b = (sample.d - sample.n) * sb;
                        if (exact && (a - b) % 6)
                            continue;
                        // The separate line 7a-b=17 is deliberately not certified.
                        if (!J && B == 4 && exact && b == 7 * a)
                            continue;
                        if (exact)
                            points++;
                        else
                            intervals++;
                        bool ok;
                        if (exact && !((b * A - a * B) % 17) && max(abs(a), abs(b)) <= 2 * R + 4) {
                            Logic g(R, {abs(b), sb * a, 0});
                            ok = test(g, a, b);
                        } else
                            ok = test(base, a, b);
                        ck(ok);
                    }
                }
            }
    }
};
int main() {
    cout << "J A B 2t radius exact intervals calls max_visits budget_splits open" << endl;
    for (auto row : vector<array<int, 4>>{{0, 3, 4, 29},
                                          {0, 2, 6, 31},
                                          {0, 2, 6, 33},
                                          {1, 3, 5, 30},
                                          {1, 3, 5, 32},
                                          {1, 2, 6, 32},
                                          {1, 2, 6, 0}}) {
        auto [j, a, b, t] = row;
        Ratio z(14, j, a, b, t);
        z.run();
        ck(z.points && z.intervals);
        cout << j << " " << a << " " << b << " " << t << " " << z.R << " " << z.points << " " << z.intervals
             << " " << z.attempts << " " << z.peak << " " << z.split << " 0" << endl;
    }
}
