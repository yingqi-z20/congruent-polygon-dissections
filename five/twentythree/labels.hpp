#pragma once
#include "project.hpp"
// The inequalities themselves are checked for every possible local triple.
// The table entries are suggestions: using arbitrary weights is safe.
struct Weight {
    int A, B, left, right, v[6][23];
    int w(int k, int r) const { return v[mod(r, 6)][mod(k, 23)]; }
    bool deficit(int k, int i, int j) const {
        for (int r = 0; r < 6; r++) {
            // By E(1,1), the only occupied row rounded to zero is zero itself.
            if (!(k % 23) && r)
                continue;
            if (!(i % 23) && r != 5)
                continue;
            if (!(j % 23) && r != 1)
                continue;
            int x = w(i, r + 1) + w(j, r - 1) - w(k, r);
            int y = w(-k, -r) - w(-i, -r - 1) - w(-j, -r + 1);
            if (x < (!(i % 23)) + (!(j % 23)) || y < !(k % 23))
                return true;
        }
        return false;
    }
};
inline constexpr Weight price_table[] = {
#include "weights.inc"
};
struct Labels {
    struct Candidate {
        Arc q;
        I low;
    };
    struct Choice {
        I low;
        Cut plane;
    };
    struct List {
        vector<Candidate> candidates;
        vector<Choice> live;
    };
    vector<List> sets;
    static bool meet(Arc &a, Arc b) {
        a.l = max(a.l, b.l);
        a.r = min(a.r, b.r);
        return a.l <= a.r;
    }
    static Arc rounded(int k) {
        int j = int(mod(k + 11, 23)) - 11;
        // E(1,1) also excludes labels strictly between zero and +/-1.
        if (!j)
            return {k * F, k * F};
        return {j == 1 ? k * F : k * F - D2, j == -1 ? k * F : k * F + D2};
    }
    void init(const Region &v, Center c) {
        Arc a = v.bounds(1, 0), b = v.bounds(0, 1);
        for (auto &w : price_table) {
            if (a.l < w.A * F - D2 || a.r > w.A * F + D2 || b.l < w.B * F - D2 || b.r > w.B * F + D2)
                continue;
            auto &list = sets.emplace_back();
            for (int k = -11; k <= 11; k++)
                for (int i = k + w.A - 1; i <= k + w.A + 1; i++)
                    for (int j = k - w.B - 1; j <= k - w.B + 1; j++) {
                        Arc s = rounded(k), p = rounded(i), m = rounded(j);
                        if (!meet(s, p - a) || !meet(s, m + b) || !w.deficit(k, i, j))
                            continue;
                        // Split only to sharpen the estimates for c.
                        I pieces = 1 + s.width() / (F / 8);
                        for (I u = 0; u < pieces; u++) {
                            Arc q{s.l + s.width() * u / pieces, s.l + s.width() * (u + 1) / pieces};
                            Arc y = p, z = m;
                            if (!meet(y, q + a) || !meet(z, q - b))
                                continue;
                            Center d = c;
                            if (d.meet(Center::row(q, 0)) && d.meet(Center::row(y, 0)) &&
                                d.meet(Center::row(z, 0)))
                                list.candidates.push_back({q, d.l});
                        }
                    }
        }
    }
    // For J=0 we have d=10, so the outer normals in the X chart have
    // half-integral directions. A nearest normal w has pi_w(v)<=H*c.
    bool refine(Arc t, I width, Center &c) {
        for (auto &s : sets) {
            s.live.clear();
            I low = Z0 + 1;
            I best[23];
            fill(best, best + 23, Z0 + 1);
            for (auto [q, l] : s.candidates) {
                if (l > c.r)
                    continue;
                Arc x = q - t;
                if (width >= 0 && x.forbidden(width))
                    continue;
                for (I k = divfloor(x.l, F); k <= divfloor(x.r, F); ++k) {
                    auto &b = best[mod(k, 23)];
                    b = min(b, l);
                }
            }
            for (int k = 0; k < 23; k++)
                if (best[k] <= c.r) {
                    low = min(low, best[k]);
                    I z = k * F + D2;
                    s.live.push_back({best[k], {-H(), co(z), sn(z), 32}});
                }
            if (low > c.r)
                return false;
            c.l = max(c.l, low);
        }
        return true;
    }
    // Each weight yields a disjunction of necessary conditions. A singleton
    // can already be imposed at the initial polytope.
    bool clip(Poly &p) const {
        for (auto &s : sets) {
            Cut last{};
            int count = 0;
            for (auto j : s.live)
                if (p.range(j.plane).first <= 0 && p.range({-U, 0, 0, -j.low * (U / Z0)}).first <= 0) {
                    ++count;
                    last = j.plane;
                    if (count >= 2)
                        break;
                }
            if (!count || (count == 1 && !p.clip(last)))
                return false;
        }
        return true;
    }
};
