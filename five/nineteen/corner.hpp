#pragma once
#include "project.hpp"
// Necessary orbit at the vertex on the positive real axis when J=0.
// A Q_s mark means at least one of P_s and M_{-s}.
struct Zero {
    Gap &g;
    I width;
    Center c;
    bool all = false;
    Arc extra{};
    bool step = false;
    vector<int> forbid;
    Zero(Gap &v) : g(v) {}
    bool init(const Region &V, I G, Center ctr) {
        c = ctr;
        g.set(V);
        g.maxsteps = 3000;
        width = Circle::ban(0, G, 8, 0);
        all = G <= 2 * F;
        if (all && (G < 2 * F || !g.trial(2 * F, 0)))
            width = max(width, 9 * D2);
        g.mark(F, F);
        forbid.resize(g.cn);
        for (int i = 0; i < g.n / 2; i++)
            if (!g.dis[i]) {
                Center p = c;
                if (!p.meet(Center::row(g.range[i], 0)))
                    g.dis[i] = 1;
            }
        for (int u = 0; u < g.cn; u++) {
            forbid[u] = !g.allow(u);
            if (!forbid[u] && all)
                for (int i : g.cols[u])
                    if (i < 2)
                        forbid[u] = 2;
        }
        // Trace the forced chain through b, b-a, ... until the
        // third candidate leaves the forbidden angular interval.
        auto a = V.bounds(1, 0), b = V.bounds(0, 1);
        step = false;
        if (!DIRECT && a.r <= F / 5 && b.l >= 10 * F && b.r <= 10 * F + F / 4) {
            step = true;
            extra = {F, 2 * b.r - N};
        }
        if (!DIRECT && a.r <= F / 8 && b.l >= 9 * F - F / 8 && b.r <= 9 * F && c.r <= Z0 * 80 / 1000) {
            step = true;
            extra = {-3 * F / 2, -F};
        }
        return true;
    }
    bool pass(Arc t) {
        if (step && width >= 0 && (extra - t).forbidden(width))
            return false;
        return g.run([&](int u) {
            if (forbid[u] == 1)
                return false;
            Arc q = g.range[u / 2];
            if (u % 2)
                q = -q;
            I m = forbid[u] == 2 ? 10 * D2 : width;
            return m < 0 || !(q - t).forbidden(m);
        });
    }
};
