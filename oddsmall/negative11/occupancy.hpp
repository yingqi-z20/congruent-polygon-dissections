#pragma once
#include "place.hpp"
#include "angles.hpp"
#include "local.hpp"
// 按每个顶点的局部赋值建立必要的位移条件。
struct MX : Mx {
    Local &G;
    Geo *geo = nullptr;
    I zmax = U;
    vector<Rule> memo;
    struct Obs {
        Part rows;
        int state = 0;
    };
    struct Anchor {
        int j;
        bool X;
        map<int, Obs> data;
        vector<int> ban, active;
    };
    vector<Anchor> roots;
    MX(Local &g, int mode, Ang a, Ang b, Ang u, I low = 0, I high = U)
        : Mx(mode, a, b, u, low, high), G(g), zmax(high) {}
    Ang label(int r) const {
        auto [i, j] = G.xy[r / 2];
        if (geo)
            return geo->value(i, j);
        if (G.half)
            return a.mult(i - j) + Ang{11 * K * j, 0};
        return a.mult(i) - b.mult(j);
    }
    bool zero(int r) const {
        auto [i, j] = G.xy[r / 2];
        if (i == j && i) {
            auto v = label(r);
            if (v.lo() > -22 * K && v.hi() < 22 * K)
                return false;
        }
        return (i - j) % 6 == 0;
    }
    void extra(Part &L, int j, int src, int q) {
        if (!geo) {
            all(L, j, src, label(q), q % 2 ? -1 : 1);
            return;
        }
        int e = q % 2 ? -1 : 1;
        auto [i, k] = G.xy[q / 2];
        for (int t = 0; t < 4; t++) {
            Ang theta =
                geo->value(i * e + (t == 0), k * e + (t == 1)) + u.mult((t == 3) - (src == 3) * e);
            I h = down(2 * j * e * K + theta.m, 2 * K);
            for (int b = -1; b <= 1; b++)
                constraint(L, theta, j, e, src, t, (2 * (h + b) + 1) * K);
        }
    }
    int create(int idx, int q, Part &L) {
        int j = roots[idx].j;
        bool xp = roots[idx].X;
        Ang ell = label(q);
        if (!xp) {
            int F = 12 - 2 * j;
            if (*min_element(G.col[q].begin(), G.col[q].end()) <= 1) {
                int e = q % 2 ? -1 : 1;
                for (int i : X)
                    if (small(Ang{2 * (e * j - i) * K, 0} + u + ell.mult(e))) {
                        if (i == 2 || (i == 1 && (m == 4 || zmin > cs(4 * K) + 4)) ||
                            (i == 3 && m == 3 && zmin > cs(5 * K) + 4))
                            return -1;
                        auto old = L.size();
                        constraint(L, u + ell.mult(e), j, e, 2, 3, (2 * i + 11) * K);
                        for (auto k = old; k < L.size(); k++)
                            L[k].d += h + U - 16;
                    }
            }
            for (int r : G.col[q]) {
                Ang v = label(r);
                v.m -= down(v.lo() + 2 * K, 22 * K) * 22 * K;
                bool alias = zero(r) && v.lo() <= 0 && v.hi() >= 0;
                if (!alias && v.hi() < 2 * F * K) {
                    if (v.lo() >= 0)
                        return -1;
                    I t = (-v.lo() + 1) / 2;
                    I s = sn(F * K - t), c = sn(K - t) - 32;
                    if (c > mul(s, zmax) + 4)
                        return -1;
                    L.push_back({0, 0, -s, c});
                }
            }
        }
        extra(L, j, xp ? 3 : 2, q);
        // 反射前后的支撑弧重叠时，该点必须在反射轴上。
        if (xp && q % 2 == 1 && small(Ang{4 * j * K, 0} + ell - u - u)) {
            for (int s : {-1, 1})
                constraint(L, ell.half() - u, j, 1, 3, -1, s * 11 * K / 2);
        }
        if (xp && q % 2 == 0) {
            ell.m -= 22 * K * down(ell.lo(), 22 * K);
            if (ell.hi() <= 22 * K && (!zero(q) || (ell.lo() > 0 && ell.hi() < 22 * K)))
                chord(L, j, ell, 1);
        }
        return 1;
    }
    // 在试算位移 v 上标出不满足的列，若其余列已无法占用，
    // 就把所标列中至少有一列必须选取的条件交回线性规划。
    bool learn(int idx, V v, Rule &out) {
        Anchor &anchor = roots[idx];
        vector<int> off;
        auto banned = [&](int q) {
            return find(anchor.ban.begin(), anchor.ban.end(), q) != anchor.ban.end();
        };
        auto enabled = [&](int q) {
            if (banned(q))
                return false;
            Obs &obs = anchor.data[q];
            if (obs.state == 0)
                obs.state = create(idx, q, obs.rows);
            if (obs.state < 0)
                return false;
            for (auto &r : obs.rows)
                if (r.eval(v) > 1e-8) {
                    off.push_back(q);
                    return false;
                }
            return true;
        };
        if (G.test(anchor.X, enabled)) {
            anchor.active.clear();
            for (int d = 0; d < G.deep; d++)
                anchor.active.push_back(G.chosen[d]);
            return false;
        }
        vector<int> ban(G.col.size());
        for (int i : off)
            ban[i] = 1;
        auto possible = [&](int q) {
            auto it = anchor.data.find(q);
            return (it == anchor.data.end() || it->second.state >= 0) && !ban[q] && !banned(q);
        };
        for (int k = int(off.size()) - 1; k >= 0; k--) {
            int i = off[k];
            ban[i] = 0;
            if (G.test(anchor.X, possible))
                ban[i] = 1;
        }
        must(!G.test(anchor.X, possible));
        for (int q : off)
            if (ban[q])
                out.push_back(anchor.data[q].rows);
        return true;
    }
    int attempts = 0;
    bool different(int p, int q) const {
        auto [x, y] = G.xy[p / 2];
        auto [i, j] = G.xy[q / 2];
        i -= x;
        j -= y;
        Ang w = geo ? geo->value(i, j) : label(q) - label(p);
        if ((i - j) % 6)
            return true;
        if (i == j && i && w.lo() > -22 * K && w.hi() < 22 * K)
            return true;
        return down(w.lo() - 1, 22 * K) == down(w.hi(), 22 * K);
    }
    // 在同一反射列发生冲突时，至少一个顶点须禁用该列。
    bool joint(V v, Rule &out) {
        if (++attempts > 24)
            return false;
        int i1 = -1, i2 = -1, q1 = -1, q2 = -1;
        for (int t = 0; t < int(roots.size()) && i1 < 0; t++) {
            auto &A = roots[t];
            if (!A.X)
                continue;
            for (int p : A.active)
                if (p % 2) {
                    Ang ell = label(p);
                    for (int s = t + 1; s < int(roots.size()); s++) {
                        auto &B = roots[s];
                        if (!B.X || !small(Ang{2 * (A.j + B.j) * K, 0} + ell - u - u))
                            continue;
                        if (find(B.active.begin(), B.active.end(), p) != B.active.end()) {
                            i1 = t;
                            q1 = p;
                            i2 = s;
                            q2 = p;
                            break;
                        }
                    }
                    if (i1 >= 0)
                        break;
                    if (!small(Ang{4 * A.j * K, 0} + ell - u - u))
                        continue;
                    for (int q : A.active)
                        if (q % 2 && p != q && small(Ang{4 * A.j * K, 0} + label(q) - u - u) &&
                            different(p, q)) {
                            i1 = i2 = t;
                            q1 = p;
                            q2 = q;
                            break;
                        }
                    if (i1 >= 0)
                        break;
                }
        }
        if (i1 < 0)
            return false;
        for (auto [idx, q] : {pair<int, int>{i1, q1}, {i2, q2}}) {
            Anchor &A = roots[idx];
            auto old = std::move(A.active);
            A.ban.push_back(q);
            bool ok = learn(idx, v, out) || joint(v, out);
            A.ban.pop_back();
            A.active = std::move(old);
            if (!ok || out.size() > 80)
                return false;
        }
        return true;
    }
    bool dynamic(V v, Rule &out) override {
        for (auto &r : memo) {
            bool valid = false;
            for (auto &p : r) {
                bool ok = true;
                for (auto &q : p)
                    if (q.eval(v) > 1e-8) {
                        ok = false;
                        break;
                    }
                if (ok) {
                    valid = true;
                    break;
                }
            }
            if (!valid) {
                out = r;
                return true;
            }
        }
        for (int i = 0; i < int(roots.size()); i++)
            if (learn(i, v, out)) {
                memo.push_back(out);
                return true;
            }
        attempts = 0;
        if (joint(v, out)) {
            memo.push_back(out);
            return true;
        }
        return false;
    }
    bool full() {
        if (geo)
            q = geo->value(1, 1) - u - u;
        if (!probe())
            return false;
        for (int j = 5; j > m; j--)
            roots.push_back({j, false, {}, {}, {}});
        for (int j : X)
            roots.push_back({j, true, {}, {}, {}});
        return search();
    }
};
