#include "graph.hpp"
void circles(int N, int R, int budget, int factor) {
    vector<Box> input;
    for (int i = 0; 2 * i < N; i++)
        for (int j = i; j < N - i; j++)
            input.push_back({i, j});
    for (int n = N; n <= 512; n *= 2) {
        Solver g(factor * n, R, budget, 6);
        vector<Box> more;
        int ranks[4] = {};
        for (auto [a, b] : input) {
            if (!keep(a, b, n))
                continue;
            if (16 * a >= 3 * n && 16 * (b + 1) <= 5 * n)
                continue;
            if (64 * (a + 1) <= n && ((64 * (b + 1) <= 17 * n && 64 * b >= 15 * n) ||
                                      (64 * (b + 1) <= 49 * n && 64 * b >= 47 * n)))
                continue;
            bool ok = g.run(a, b, 1, 1, n);
            ranks[ok ? g.rank : 3]++;
            if (!ok)
                for (int i : {0, 1})
                    for (int j : {0, 1})
                        more.push_back({2 * a + i, 2 * b + j});
        }
        cout << "n " << n << " positions " << factor * n << " cells " << g.tasks
             << " ranks <=2 or split";
        for (auto c : ranks)
            cout << " " << c;
        cout << " tests " << g.calls << " visits " << g.steps << " cutoffs " << g.over << endl;
        input.swap(more);
        if (input.empty())
            return;
    }
    ck(false);
}
void corners() {
    Logic p(3);
    p.maxsteps = 5000;
    vector<pair<int, int>> points;
    for (auto [i, j] : p.xy)
        if (i > 0 && j > 0 && gcd(i, j) == 1)
            points.push_back({j, i});
    sort(points.begin(), points.end(),
         [](auto a, auto b) { return a.first * b.second < b.first * a.second; });
    auto test = [&](int c, int a, int b) {
        auto free = [&](int z) {
            auto [i, j] = p.xy[z / 2];
            int step = ((!c ? -j : c + j) % 4 + 4) % 4;
            if (!c) {
                int v = i * a - j * b;
                return !((step == 0 && v < 0) || (step == 3 && v >= 0));
            }
            return !((step == 0 && i + j <= 0 && j <= 0) || (step == 3 && i + j >= 1 && j >= (c == 1)));
        };
        ck(!p.run(
            [&](int k) {
                for (int r : p.cols[k])
                    if (!free(r))
                        return false;
                return true;
            },
            c ? 0 : -1));
    };
    int u = 0, v = 1;
    for (auto [a, b] : points) {
        test(0, a, b);
        test(0, u + a, v + b);
        u = a;
        v = b;
    }
    test(0, u + 1, v);
    for (int c : {1, 2})
        test(c, 0, 0);
    cout << "axial " << 2 * points.size() + 1 << " 2" << endl;
}
int main() {
    corners();
    circles(64, 2, 16, 2);
    circles(128, 3, 120, 3);
    circles(192, 4, 500, 2);
}
