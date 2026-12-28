#pragma once
#include "project.hpp"
// A=1,B=5, (1-a)/(5-b) in [1/2,1]. Test the two ratios in
// units of (5-b)/4. All decisions use integer arithmetic.
struct Tilt {
    static constexpr int R = 8;
    static constexpr int K = 8 * (R + 1);
    int cases = 0, maxvisits = 0;
    Tilt() {
        ck(Circle::ban(0, 4 * F, 5, 0) >= 5 * D2);
        Logic g(R);
        g.maxsteps = 1000;
        // The first and last t-cells represent infinite tails.
        for (int a : {2, 3})
            for (int t = -K - 1; t <= K; t++) {
                auto allow = [&](int u) {
                    for (int z : g.cols[u]) {
                        auto [i, j] = g.xy[z / 2];
                        int w = int(mod(i - 5 * j + 6, 13)) - 6;
                        int x = 4 * j - i * a, y = x - i;
                        if (!w && ((i - j) % 6 || x * y > 0))
                            return false;
                        if (abs(w) == 1 && max(w * x, w * y) < 0)
                            return false;
                    }
                    auto [i, j] = g.xy[u / 2];
                    int e = (u % 2 ? -1 : 1);
                    int k = int(mod(2 * e * (i - 5 * j) + 1 + 13, 26)) - 13;
                    int x = e * (4 * j - i * a), y = x - e * i;
                    ck(abs(x) <= K && abs(y) <= K);
                    if (abs(k) < 5)
                        return false;
                    if (k == 5 && max(x, y) <= t)
                        return false;
                    if (k == -5 && min(x, y) >= t + 1)
                        return false;
                    return true;
                };
                ck(!g.run(allow));
                cases++;
                maxvisits = max(maxvisits, g.visits);
            }
        ck(cases == 292);
    }
    static bool applies(const Region &V, Arc t, I G) {
        if (G > 4 * F || t.l < 25 * D2 - F / 64 || t.r > 25 * D2 + F / 64)
            return false;
        Arc b = V.bounds(0, 1);
        if (b.r > 5 * F || b.l < 5 * F - F / 64 || V.positive({2, -1, 3}) || V.positive({-1, 1, -4}))
            return false;
        static const Tilt proof;
        return proof.cases == 292;
    }
};
