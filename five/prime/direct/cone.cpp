
#define DIRECT 1
#include "../../seventeen/logic.hpp"
#include <iostream>
#include <numeric>
using namespace std;
// Ratio A / D in (0,1). One turn large. Use units 4d per D.
struct Cone : Logic {
    vector<int> code;
    int a, d, g;
    I trials = 0, total = 0, over = 0, cells = 0, opened = 0, groups = 0;
    Cone(int r) : Logic(r), code(xy.size()) {}
    void setup(int A, int D) {
        a = A;
        d = D;
        g = 12 * (d + a);
        int j = 0;
        for (auto [x, y] : xy)
            code[j++] = 4 * x * a + 2 * y * (a - d);
    }
    bool check(int sign, int budget, int H) {
        auto u = run(
            [&](int col) {
                int j = col / 2, w = sign * (code[j] - (col % 2 ? H : 0));
                return xy[j].second % 2 ? w > -budget : w < 1 - col % 2;
            },
            0);
        trials++;
        total += visits;
        over += visits > maxsteps;
        return u;
    }
    bool possible(int H) {
        int i = 0, j = g / 2;
        // odd levels 1,...,g-1. Find any lower bound on the first
        // index that can work on the minus side, then test the plus side.
        while (i < j) {
            int t = (i + j) / 2;
            if (check(1, 2 * t + 1, H))
                j = t;
            else
                i = t + 1;
        }
        return i < g / 2 && check(-1, g - 2 * i - 1, H);
    }
    bool test(int A, int D, int R) {
        if (A * 3 == D)
            return true;
        setup(A, D);
        groups++;
        for (int h = a - d; h < 2 * a; h++) {
            cells++;
            if (possible(4 * h + 2)) {
                opened++;
                cout << "open " << a << " " << d << " " << h << " " << visits << " r " << R << endl;
                return false;
            }
        }
        return true;
    }
};
// For A<D exclude a gap longer than A+D using only five empty rows.
// The three cases are A/D in (0,1/3), (1/3,1/2], (1/2,1).
void gap_check() {
    Logic v(3);
    for (int part = 0; part < 3; part++) {
        vector<pair<int, int>> missing = {{1, -2}, {1, 0}, {2, -2}};
        if (part == 0)
            missing.insert(missing.end(), {{-2, -2}, {0, -2}});
        else
            missing.insert(missing.end(), {{2, 0}, {part == 1 ? 2 : 1, 2}});
        bool possible = v.run([&](int u) {
            for (int j : v.cols[u])
                if (find(missing.begin(), missing.end(), v.xy[j / 2]) != missing.end())
                    return false;
            return true;
        });
        ck(!possible);
        cout << "gap case " << part << " nodes " << v.visits << endl;
    }
}
int main() {
    gap_check();
    constexpr int r = 10, m = 4 * r + 10;
    Cone t(r);
    t.maxsteps = 150000;
    vector<pair<int, int>> cuts;
    for (int d = 1; d <= m; d++)
        for (int a = 0; a <= d; a++)
            if (gcd(a, d) == 1)
                cuts.push_back({a, d});
    sort(cuts.begin(), cuts.end(),
         [](auto i, auto j) { return i.first * j.second < j.first * i.second; });
    for (int i = 1; i < int(cuts.size()); i++) {
        auto [a, d] = cuts[i - 1];
        auto [b, e] = cuts[i];
        if (a && d % 3 == 0)
            t.test(a, d, r);
        t.test(a + b, d + e, r);
    }
    cout << "cone groups " << t.groups << " cells " << t.cells << " tests " << t.trials << " nodes "
         << t.total << " limits " << t.over << " open " << t.opened << endl;
    ck(t.opened == 0 && t.cells > 0);
}
