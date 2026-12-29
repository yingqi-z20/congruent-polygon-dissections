// The region B < h/2 outside the cone. All turn lengths are in units of 1/N.
#define DIRECT 1
#include "../../seventeen/gap.hpp"
#include <iostream>
using namespace std;
const I half = N / 2;
struct Both : Bank {
    static constexpr int r = 10, budget = 14000, depth = 10, steps = 20, prec = 1024;
    static constexpr I p0 = 23, g0 = N / 4;
    I calls = 0, open = 0, cells = 0, stepsTaken = 0, orders = 0, branches = 0, limited = 0;
    I S, dg, ip, im;
    vector<char> ban[2];
    vector<int> sold[2];
    struct Hit {
        int u, v;
    };
    Ray cut;
    bool Pforbid(int sg, Arc a, I L) const {
        if (sg < 0)
            a = -a;
        I x = mod(a.l, N);
        if (!a.width())
            return x > 0 && x < L;
        return x + a.width() <= L;
    }
    bool Mforbid(int sg, Arc a, I L, Arc H) const {
        auto b = a - H;
        if (sg < 0)
            b = -b;
        I x = mod(b.l, N);
        return x + b.width() < L;
    }
    bool run(Gap &g, int j, I L, Arc H) {
        ++calls;
        bool t = g.run(
            [&](int u) {
                if (ban[j][u])
                    return false;
                return u % 2 ? !Mforbid(1 - 2 * j, g.range[u / 2], L, H)
                             : !Pforbid(1 - 2 * j, g.range[u / 2], L);
            },
            0);
        if (t)
            sold[j] = g.sol;
        return t;
    }
    // An M label near H must be strictly below H on the minus side
    // and strictly above H on the plus side. If the affine expressions
    // are in the opposite order throughout V, at least one is absent.
    bool order(Gap &g, const Region &V, I l1, I l2, Arc H, int skip = -1) {
        ++orders;
        if (++stepsTaken > 150) {
            ++limited;
            return true;
        }
        if ((skip != 0 && !run(g, 0, l1, H)) || (skip != 1 && !run(g, 1, l2, H)))
            return false;
        if (sold[0].empty() || sold[1].empty())
            return true;
        Hit t{-1, -1};
        for (int u : sold[0])
            if (u % 2) {
                auto a = g.range[u / 2];
                auto k = divfloor(a.mid() - H.mid() + half, N);
                if (a.r - k * N - H.l >= l1 || a.l - k * N < H.l - H.width() - N / 6)
                    continue;
                for (int v : sold[1])
                    if (v % 2) {
                        auto b = g.range[v / 2];
                        auto m = divfloor(b.mid() - H.mid() + half, N);
                        if (H.r - (b.l - m * N) >= l2 || b.r - m * N > H.r + H.width() + N / 6)
                            continue;
                        auto [x, y] = g.xy[u / 2];
                        auto [z, w] = g.xy[v / 2];
                        Ray R{x - z, w - y, -17 * (k - m)};
                        if (!V.positive(-R)) {
                            t = {u, v};
                            break;
                        }
                        if (V.split(R) && !cut)
                            cut = R;
                    }
                if (t.u >= 0)
                    break;
            }
        if (t.u < 0)
            return true;
        ++branches;
        for (int j = 0; j < 2; j++) {
            int u = j ? t.v : t.u;
            ban[j][u] = 1;
            auto buf = sold[1 - j];
            bool res = order(g, V, l1, l2, H, 1 - j);
            sold[1 - j] = std::move(buf);
            ban[j][u] = 0;
            if (res)
                return true;
        }
        return false;
    }
    // p and m are lower bounds for the two one-sided forbidden lengths.
    // An inconclusive local search can only enlarge the upper bounds.
    bool solve(Gap &g, const Region &V, I p, I m, Arc H) {
        stepsTaken = 0;
        if (!order(g, V, p, m, H))
            return false;
        I hp = ip, hm = im;
        if (H.width() <= N / 16) {
            auto mx = [&](int j, I lo, I hi) {
                if (run(g, j, hi, H))
                    return hi;
                while (hi - lo > N / prec) {
                    I v = (lo + hi) / 2;
                    if (run(g, j, v, H))
                        lo = v;
                    else
                        hi = v;
                }
                return hi;
            };
            hp = mx(0, p, hp);
            if (hp + m < S && !run(g, 1, S - hp, H))
                return false;
            hm = mx(1, max(m, S - hp), hm);
            if (hp + hm < S)
                return false;
            p = max(p, S - hm);
            m = max(m, S - hp);
            stepsTaken = 0;
            if (!order(g, V, p, m, H))
                return false;
        }
        if (H.width() > N / prec) {
            return solve(g, V, p, m, {H.l, H.mid()}) || solve(g, V, p, m, {H.mid(), H.r});
        }
        for (int i = 0; i < 2; i++)
            for (int u : sold[i])
                if (!cut && u % 2 == 0) {
                    auto l = g.range[u / 2];
                    if (!l.width())
                        continue;
                    auto [x, y] = g.xy[u / 2];
                    Ray R{x, -y, -17 * divfloor(l.mid() + half, N)};
                    if (V.split(R))
                        cut = R;
                }
        return true;
    }
    bool feasible(Gap &g, const Region &V, I G) {
        g.set(V);
        g.maxsteps = budget;
        for (auto &v : ban)
            v.assign(g.cn, 0);
        dg = G;
        auto trygap = [&](I start) {
            I lo = 0, hi = start;
            while (hi - lo > N / prec) {
                I v = (lo + hi) / 2;
                if (g.trial(v, 0))
                    lo = v;
                else
                    hi = v;
            }
            return hi;
        };
        dg = trygap(dg);
        S = N - dg - 2 * min(dg, (N + p0 - 1) / p0);
        auto lim = [&](int j, I l, I h) {
            auto q = [&](I d) { return run(g, j, d, {0, N}); };
            if (!q(l))
                return I(0);
            if (q(h))
                return h;
            while (h - l > N / prec) {
                I v = (l + h) / 2;
                if (q(v))
                    l = v;
                else
                    h = v;
            }
            return h;
        };
        ip = lim(0, S - half, half);
        if (!ip)
            return false;
        im = lim(1, S - ip, half);
        if (!im)
            return false;
        ip = lim(0, S - im, ip);
        if (!ip || ip + im < S)
            return false;
        I s = ip + im - S;
        int k = min<I>(steps, 1 + prec * s / N);
        for (int i = 0; i < k; i++) {
            I low = S - im + s * i / k, hi = S - im + s * (i + 1) / k;
            for (I h = 0; h < N; h += N / 4) {
                cut = {};
                if (solve(g, V, low, S - hi, {h, h + N / 4}))
                    return true;
            }
        }
        return false;
    }
    void scan(const Region &V, I G, int dep = 0) {
        ck(dep < 200);
        ++cells;

        auto a = V.bounds(1, 0), b = V.bounds(0, 1);
        I W = max(a.width(), b.width());
        bool done = W <= (N >> depth);
        int useR = (W > N / 24 ? 2 : W > N / 100 ? 3 : done ? r : min(r, 5));
        auto &g = get(V, useR);
        if (!feasible(g, V, G))
            return;
        auto G1 = dg;
        if (done && !cut) {
            open++;
            cout << "open " << V.dim() << " G " << dg << " bounds " << ip << " " << im;
            for (auto p : V.v)
                cout << " " << p.x << " " << p.y << " " << p.h;
            cout << "\n";
            return;
        }
        auto z = cut ? cut : a.width() >= b.width() ? Ray{F, 0, -a.mid()} : Ray{0, F, -b.mid()};
        ck(V.split(z));
        V.divide(z, [&](auto &U, int) { scan(U, G1, dep + 1); });
    }
    void all() {
        Region::start().divide({0, 2, -17}, [&](const Region &v, int axis) {
            if (axis > 0)
                v.divide({40, 80, -41 * 17}, [&](const Region &w, int side) {
                    if (side > 0)
                        scan(w, g0);
                });
        });
        cout << "front cells " << cells << " endpoint tests " << calls << " orders " << orders
             << " branches " << branches << " order limits " << limited << " open " << open << endl;
        ck(open == 0 && cells > 0);
    }
};
int main() {
    Both verify;
    verify.all();
}
