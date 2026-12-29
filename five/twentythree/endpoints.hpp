#pragma once
#include "project.hpp"
struct Endpoints {
    Gap &g;
    const Model &m;
    I G;
    Center c;
    int d;
    vector<int> vx[2], bad;
    Endpoints(Gap &h, const Model &a) : g(h), m(a), d(a.d) {}
    void init(const Region &v, I u, Center ctr) {
        ck(6 <= d && d <= 10 && m.J <= 11 && u <= N / 2);
        g.set(v);
        G = u;
        c = ctr;
        g.maxsteps = 2500;
        for (int p = 0; p < 2; ++p) {
            int j = p ? d : -d;
            I z = 2 * d * F - N / 2;
            Ray rr;
            for (int i = 0; i < g.cn / 2; i++)
                vx[p].push_back(g.permit(i, j < 0 ? z : 0, j < 0 ? 0 : z, rr));
        }
        g.mark((m.J + 1) * F, m.J ? 0 : F);
        for (int i = 0; i < g.n / 2; ++i) {
            Center a = c;
            if (!g.dis[i] && !a.meet(Center::row(g.range[i], m.J)))
                g.dis[i] = 1;
        }
        for (int i = 0; i < g.cn; i++)
            bad.push_back(!g.allow(i));
    }
    static bool within(Arc s, I l, I r) { return l <= r && mod(s.l - l, N) + s.width() <= r - l; }
    I bound(int p, Arc t) {
        int j = p ? d : -d;
        I k = max(I(0), Circle::slope(m.e, G));
        for (int i : g.cols[0])
            k = max(k, Circle::low(g.range[i / 2] + t + j * D2));
        // For the negative column with shift s, q=s+2t
        // is forbidden in [-d, -2 arg(v)] (positive endpoint),
        // or in [-2 arg(v), d] (negative endpoint).
        // The two endpoint projections give 2|arg(v)| < width.
        I width = N / 2 - d * F;
        for (I a = min(G / 2, 5 * F); a >= F / 4; a -= F / 4) {
            I z = co(a) - 2;
            if (z <= k)
                continue;
            auto ok = [&](int i) {
                if (!(i & 1) && !vx[p][i / 2])
                    return false;
                if ((i & 1) && within(g.range[i / 2] + t + t, p ? -d * F : width, p ? -width : d * F))
                    return false;
                for (int w : g.cols[i])
                    if ((g.range[w / 2] + t + j * D2).forbidden(a))
                        return false;
                return true;
            };
            if (g.run(ok, 0))
                break;
            k = z;
        }
        return k;
    }
    bool trial(Arc t) {
        // For each X endpoint, bound pi_{+/-d/2}(v)/c separately.
        // An inner normal is excluded if even this lower bound
        // exceeds the necessary projection at a Y contact.
        I L = bound(0, t), R = bound(1, t);
        I K = m.J == 0 ? H() : co((m.J - 1) * D2);
        I rhs = (K + 4) * (sn(2 * d * D2) + 2);
        I l = 100 * F, r = -100 * F;
        for (int i = 1 - d; i < d; i += 2) {
            if ((sn((d - i) * D2) - 2) * L + (sn((d + i) * D2) - 2) * R > rhs) {
                l = min(l, (i - 1) * D2);
                r = max(r, (i + 1) * D2);
            }
        }
        if (l >= r)
            return true;
        auto ok = [&](int i) {
            if (bad[i])
                return false;
            Arc a = g.range[i / 2] + (-m.J * D2);
            if (i & 1)
                a = -a;
            return !within(a - t, l, r);
        };
        return g.run(ok);
    }
};
