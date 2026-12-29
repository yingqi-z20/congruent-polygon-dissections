#pragma once
#include "gap.hpp"
#include "test.hpp"
// The coordinate unit is 1/19 turn. Vertex indices of the mother polygon
// below are doubled. j odd is the chart obtained by a half-turn (c was negative).
constexpr I D2 = F / 2;
constexpr I Z0 = 65536;
#if defined(P19_WORD) && !DIRECT
// At the full Y vertex -j/2 we use the positive gap of length j+1.
// Cut just after zero. The lifted integer orbit then has maximum zero.
// The common divisor of the two steps is at most (a+b)/8.
inline bool shortSpan(const Region &v, int j) {
    const I q = (j + 1) * F;
    return j && v.bounds(0, 1).r < q && 8 * (N - q) < 43 * v.bounds(1, 1).l;
}
#endif
inline int dist0(int j) {
    j = int(mod(j, 38));
    return min(j, 38 - j);
}
inline I upperG(const Region &v) {
    if (DIRECT) return N / 4;
    auto b = v.bounds(0, 1), d = v.bounds(1, 1);
    I l = max(2 * F / 3, d.l);
    I r = min((v.bounds(-1, 1).r + 5) / 6, (d.r + 7) / 8);
    I z = min(N - 23 * l / 8, N - 3 * l + r);
    if (b.l >= N / 2)
        return N / 2;
    if (b.r > N / 2)
        return max(N / 2, z);
    return max(b.r, z);
}
inline bool forced(const Region &v, int j) {
    return j > 0 && (v.bounds(0, 1).r <= j * F || v.bounds(1, 1).r <= (j + 1) * F);
}
struct Chain {
    int ell;          // doubled index of the middle in the mother chart
    vector<int> A, B; // complete Y pairs and X contacts relative to ell
    bool alone(int g) const {
        for (int z : B)
            if (mod(2 * ell + z + g, 38) == 0)
                return false;
        return true;
    }
    bool ok(const Region &v, Arc t) const {
        Arc a = v.bounds(1, 0), b = v.bounds(0, 1);
        bool near[3] = {};
        for (int g : B) {
            Arc r = t + g * D2;
            for (int j : A)
                if (forced(v, j)) {
                    if ((r + a + j * D2).forbidden(F) || (r - b + (-j * D2)).forbidden(F))
                        return false;
                }
            near[0] |= r.forbidden(F);
            near[1] |= (r + a).forbidden(F);
            near[2] |= (r - b).forbidden(F);
        }
        if (A[0] == 0 && ((a.r <= F && near[2]) || (near[0] && near[1] && near[2])))
            return false;
        return true;
    }
};
inline vector<Chain> chains(int J, int d) {
    vector<Chain> out;
    int e = J % 2;
    for (int l = 2 + e; l + 2 * d < 38 - e; l += 2) {
        for (int a = 0; a < (1 << (d - 1)); ++a) {
            int mask = (1 | (1 << d) | (a << 1));
            Chain z{l + d, {}, {}};
            int used = 0;
            for (int k = 0; k <= d; k++)
                if (mask & (1 << k)) {
                    z.B.push_back(2 * k - d);
                    used |= 1 << dist0(l + 2 * k);
                }
            if (!(used & (1 << (18 + e))))
                continue;
            for (int j = e; j <= 18 + e; j += 2)
                if (!(used & (1 << j)))
                    z.A.push_back(j);
            if (!z.A.empty() && z.A.back() == J)
                out.push_back(z);
        }
    }
    return out;
}
struct Model {
    int J, d, e;
    vector<Chain> forms;
    vector<int> A, B;
    Model(int j, int span, int index = -1) : J(j), d(span), e(j % 2) {
        ck(J >= 0 && J <= 15 && d >= 1 && d <= 8);
        forms = chains(J, d);
        ck(!forms.empty());
        if (index >= 0) {
            Chain p = forms.at(index);
            forms = {p};
        }
        A = forms.front().A;
        B = forms.front().B;
        for (auto &p : forms) {
            auto meet = [](vector<int> &a, const vector<int> &b) {
                vector<int> r;
                set_intersection(a.begin(), a.end(), b.begin(), b.end(), back_inserter(r));
                a.swap(r);
            };
            meet(A, p.A);
            meet(B, p.B);
        }
        ck(A.front() == e && A.back() == J && B.front() == -d && B.back() == d);
    }
    bool complete(int g, I G) const {
        for (auto &p : forms)
            if (!p.alone(g) || G > dist0(p.ell + g) * F)
                return false;
        return true;
    }
    bool normals(const Region &v, Arc t) const {
        for (auto &p : forms)
            if (p.ok(v, t))
                return true;
        return false;
    }
};
struct Center {
    I l = 0, r = Z0;
    bool possible() const { return l <= r; }
    bool meet(Center p) {
        l = max(l, p.l);
        r = min(r, p.r);
        return possible();
    }
    static Center linear(I v, I d) {
        // outer rounding of v <= d*c, 0 <= c <= 1
        Center s;
        if (v > 0)
            s.l = d <= 0 ? Z0 + 1 : min(Z0 + 1, v * Z0 / d);
        if (v > d)
            s.r = d >= 0 ? -1 : max(I(-1), Z0 - (v - d) * Z0 / (-d));
        return s;
    }
    static Center row(Arc a, int j) {
        Center s;
        if (a.width() >= N / 2)
            return s;
        for (int k = 0; k < 19; k++) {
            I w = k * F + ((1 - j % 2) * D2);
            auto at = [&](I t) { return linear(co(w - t + j * D2) - H() - 16, co(w - t) - co(w)); };
            Center l = at(a.l), r = at(a.r);
            if (!s.meet({min(l.l, r.l), max(l.r, r.r)}))
                return s;
        }
        // Backward chord r in (0,1): c*sin(pi*(j+1-r)/19) >= sin(pi*(1-r)/19).
        I q = mod(-a.l, N);
        if (j && q <= F && a.width() <= q && q > 0) {
            s.meet(linear(sn((F - q) / 2) - 80, sn(((j + 1) * F - q + 1) / 2)));
        }
        return s;
    }
    void global(I G, int j, int d) {
        if (j % 2)
            r = (H() + 2 + U / Z0 - 1) / (U / Z0);
        I k = (G + 1) / 2;
        if (j)
            meet(linear(-sn(k - j * D2) - 12, -sn(k)));
        I S = sn(d * D2), C = co(k);
        for (I u = 0; u <= 16; u++)
            meet(linear(S * S / U - U - U * u * u / 256 - 32, -u * U / 8 - 2 * S * C / U));
    }
};
struct Limits {
    Center c;
    vector<Center> req;
    // If c <= 1/160, the rows meeting a given mother vertex have a
    // canonical nearest integer. See 整数步.md for the directed-cycle test.
    static bool drift(const Region &V, int J) {
        auto a = V.bounds(1, 0), b = V.bounds(0, 1);
        int A = int((a.mid() + D2) / F), B = int((b.mid() + D2) / F);
        if (max({A * F - a.l, a.r - A * F, B * F - b.l, b.r - B * F}) > F / 4)
            return false;
        if ((a.r <= A * F && b.l >= B * F) || (a.l >= A * F && b.r <= B * F))
            return true;
        if (!A || A == B)
            return true;
        if (A <= J && min(B, 19 - B) <= J) {
            if (B >= 10)
                return true;
            int g = gcd(A, B);
            if ((A - B) % (6 * g) || gcd(A / g, 6) != 1 || gcd(B / g, 6) != 1)
                return true;
            auto z = V.bounds(B, -A);
            if (z.l > 0 || z.r < 0)
                return true;
        }
        return false;
    }
    // If a drift obstruction applies, some L_s has to be within e/2
    // of a half-integer, e = max distance of a,b to the nearest integers.
    // In the orbit of p_0 this brings a whole triple of rows near known
    // half-integers. Project to their respective outer normals.
    static I triple(const Region &V) {
        auto a = V.bounds(1, 0), b = V.bounds(0, 1);
        I A = (a.mid() + D2) / F, B = (b.mid() + D2) / F;
        I r = max({A * F - a.l, a.r - A * F, B * F - b.l, b.r - B * F});
        I bound = Z0;
        if (r >= F / 5)
            return Z0 / 160;
        I low = co((5 * r + 1) / 2) - 2;
        for (I k = 0; k < 19; k++) {
            I p = 0;
            for (I w : {k, k + A, k - B}) {
                I v = co(w * F + D2);
                p = max(p, Center::linear(low - H() - 2, low - v + 2).l);
            }
            bound = min(bound, p);
        }
        return max(Z0 / 160, bound);
    }
    bool refine(Gap &g, const Model &M, I G, const Region &V) {
        c = {};
        c.global(G, M.J, M.d);
        if (!DIRECT && drift(V, M.J))
            c.l = max(c.l, M.J ? Z0 / 160 : triple(V));
        if (!c.possible())
            return false;
        g.maxsteps = 650;
        req.resize(g.n / 2);
        for (auto it = M.A.rbegin(); it != M.A.rend(); ++it) {
            int j = *it;
#if defined(P19_WORD) && !DIRECT
            if (shortSpan(V, j)) {
                // Three occupied rows, and the two adjacent layers forced
                // by the upper endpoint of the lifted walk.
                for (int i = 0; i <= 2; ++i)
                    for (auto w : vector<pair<int,int>>{{-i,-i}, {-i-1,-i}, {-i,-i-1}})
                        if (!c.meet(Center::row(V.bounds(w.first, w.second), j)))
                            return false;
            }
#endif
            g.mark((j + 1) * F, j ? 0 : F);
            for (int i = 0; i < g.n / 2; i++)
                if (!g.dis[i])
                    req[i] = Center::row(g.range[i], j);
            auto test = [&](Center d) {
                return g.run([&](int u) {
                    Center s = d;
                    for (int i : g.cols[u])
                        if (g.dis[i / 2] || !s.meet(req[i / 2]))
                            return false;
                    return true;
                });
            };
            if (!test(c))
                return false;
            // Closed halves, with the midpoint retained on both sides.
            I a = c.l, b = c.r;
            while (b - a >= Z0 / 128) {
                I mid = (a + b) / 2;
                if (test({a, mid}))
                    b = mid;
                else
                    a = mid;
            }
            c.l = a;
            if (!j)
                continue;
            b = c.r;
            while (b - a >= Z0 / 128) {
                I mid = (a + b) / 2;
                if (test({mid, b}))
                    a = mid;
                else
                    b = mid;
            }
            c.r = b;
        }
        return true;
    }
};
inline bool circle(Poly &p, I G, I g) {
    I f = co((G + 1) / 2), x = co(g), y = sn(g), s = U - f * f / U;
    for (I k : {0, 2, 4, 1, 3, 6, 8})
        if (!p.clip({f + s * k / 8, -x, -y, s * k * k / 128 + 48}))
            return false;
    return true;
}
