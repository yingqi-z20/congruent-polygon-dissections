#pragma once
#include "../negative11/normalize.hpp"
namespace Dual {
struct Positive : Core {
    int a, b, l, side;
    bool radial;
    Positive(Local &group, int a, int b, int l, int g, int side, bool radial, int sa = 0,
             int sb = 0, int sl = 0)
        : Core(group, g), a(a), b(b), l(l), side(side), radial(radial) {
        assumption(0, -U);
        if (a + b == 1)
            assumption(3, -U, 4, -U);
        if (a + b == 2 && radial)
            assumption(3, -U, 4, -U);
        if (a + b == 11)
            assumption(3, U, 4, U);
        if (!a)
            assumption(3, -U);
        if (!b)
            assumption(4, -U);
        if (a == 11)
            assumption(3, U);
        if (b == 11)
            assumption(4, U);
        if (a == b) {
            int t = 1 - 2 * side;
            assumption(3, t * U, 4, -t * U);
        }
        if (sa)
            assumption(3, -sa * U);
        if (sb)
            assumption(4, -sb * U);
        if (sl)
            assumption(5, -sl * U);
        roots.push_back({0, false, {}});
        for (int j = 1; j <= 5; j++) {
            Row r;
            r.a[0] = radial ? 0 : -U;
            r.a[1] = -cs(2 * j * K);
            r.a[2] = -sn(2 * j * K);
            r.a[D] = -16;
            rows.push_back(r);
            roots.push_back({j, true, {}});
            apply(rows, j, true, 0, 0, 1);
        }
    }
    bool full(int i) const { return i == 5 || (radial && (i == 3 || i == 4)); }
    void apply(Part &L, int j, bool xp, int i, int v, int e, bool direct = false) {
        for (int t = 0; t < 4; t++) {
            int x = e * i + (t == 0), y = -e * v - (t == 1), z = (t == 3) - xp * e;
            int f = abs(x) + abs(y) + abs(z);
            int k = e * j + x * a + y * b + z * l;
            for (int s : {-1, 1}) {
                int n = 2 * k + s, u = 2 * e * j + s;
                Row r;
                if (xp)
                    r.a[1] = -cs(u * K), r.a[2] = -e * sn(u * K);
                else
                    r.a[0] = -cs(u * K);
                if (t == 3)
                    r.a[1] += cs(n * K), r.a[2] += sn(n * K);
                else
                    r.a[0] += cs(n * K);
                r.a[3] = s * x * sn(K);
                r.a[4] = s * y * sn(K);
                r.a[5] = s * z * sn(K);
                r.a[6] = -((I(2) * U * f * (f + 3) + 7 * grid - 1) / (7 * grid) + 128);
                L.push_back(r);
                if (t == 3 && ((direct && 1 <= (k % 11 + 11) % 11 && (k % 11 + 11) % 11 <= 5) ||
                               (xp && e < 0 && (k - j) % 11 == 0))) {
                    for (int t = 0; t < D; t++)
                        r.a[t] = -r.a[t];
                    L.push_back(r);
                }
            }
        }
    }
    int create(const Anchor &p, int q, Part &L) override {
        int j = p.j;
        bool xp = p.X;
        auto [u, v] = G.xy[q / 2];
        int e = q % 2 ? -1 : 1;
        bool direct = false;
        if (!xp) {
            for (int r : G.col[q]) {
                auto [i, k] = G.xy[r / 2];
                int h = ((i * a - k * b) % 11 + 11) % 11;
                if (r <= 1)
                    direct = true;
                if (!h) {
                    if ((i - k) % 6 || (i == k && i != 0 && a == b) ||
                        (i == -k && i != 0 && a + b == 11) || (i == 0 && k) || (k == 0 && i))
                        return -1;
                    for (int s : {-1, 1}) {
                        Row f;
                        f.a[3] = s * i * U;
                        f.a[4] = -s * k * U;
                        L.push_back(f);
                    }
                }
                if (h == 1 || h == 10) {
                    int s = h == 1 ? 1 : -1;
                    Row f;
                    f.a[3] = -s * i * U;
                    f.a[4] = s * k * U;
                    L.push_back(f);
                }
            }
            if (direct) {
                int h = e * (u * a - v * b) + l;
                for (int i = 1; i <= 5; i++)
                    if (full(i)) {
                        int k = ((h - i) % 11 + 11) % 11;
                        if (!k)
                            return -1;
                        if (k == 1 || k == 10) {
                            int s = k == 1 ? 1 : -1;
                            Row f;
                            f.a[3] = -s * e * u * U;
                            f.a[4] = s * e * v * U;
                            f.a[5] = -s * U;
                            L.push_back(f);
                        }
                    }
            }
        }
        apply(L, j, xp, u, v, e, direct);
        return 1;
    }
};
} // namespace Dual
