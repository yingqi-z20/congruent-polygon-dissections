#pragma once
#include "local.hpp"
namespace Dual {
constexpr int D = 6, J = D + 1;
using Vec = array<double, D>;
using Base = array<int, J>;
using Weights = array<double, J>;
struct Row {
    array<I, J> a{};
    double eval(const Vec &v) const {
        double d = a[D];
        for (int i = 0; i < D; i++)
            d += a[i] * v[i];
        return d / U;
    }
};
using Part = vector<Row>;
using Rule = vector<Part>;
struct LP {
    vector<Row> rows;
    LP() {
        for (int i = 0; i < D; i++) {
            Row r;
            r.a[i] = U;
            r.a[D] = -U;
            rows.push_back(r);
        }
        Row r;
        r.a.fill(-U);
        r.a[D] = -D * U;
        rows.push_back(r);
        for (int i = 0; i < D; i++) {
            Row r;
            r.a[i] = -U;
            r.a[D] = -U;
            rows.push_back(r);
        }
    }
    // 浮点单纯形法提议，整数乘数验证。归一化后每个自由变量绝对值 ≤1。
    bool conflict(Base A, const Weights &lambda) {
        W sum[J] = {};
        for (int i = 0; i < J; i++) {
            if (!(lambda[i] >= -.1 && lambda[i] <= 1.1))
                return false;
            I w = max<I>(0, llround(lambda[i] * (1LL << 40)));
            for (int k = 0; k < J; k++)
                sum[k] += W(w) * rows[A[i]].a[k];
        }
        W d = sum[D];
        for (int i = 0; i < D; i++)
            d -= sum[i] < 0 ? -sum[i] : sum[i];
        return d > 0;
    }
    bool point(Vec &v) {
        Base A;
        iota(A.begin(), A.end(), 0);
        for (int iter = 0; iter < 120; iter++) {
            double T[J][2 * J] = {};
            for (int i = 0; i < J; i++) {
                for (int j = 0; j < J; j++)
                    T[i][j] = j == D ? 1 : double(rows[A[i]].a[j]) / U;
                T[i][J + i] = 1;
            }
            for (int i = 0; i < J; i++) {
                int k = i;
                for (int b = i + 1; b < J; b++)
                    if (abs(T[b][i]) > abs(T[k][i]))
                        k = b;
                if (abs(T[k][i]) < 1e-12)
                    return true;
                if (k != i)
                    swap(T[k], T[i]);
                double t = 1 / T[i][i];
                for (int j = i; j < 2 * J; j++)
                    T[i][j] *= t;
                for (int b = 0; b < J; b++)
                    if (b != i) {
                        double f = T[b][i];
                        for (int j = i; j < 2 * J; j++)
                            T[b][j] -= f * T[i][j];
                    }
            }
            Weights lambda;
            double g = 0;
            for (int i = 0; i < J; i++) {
                lambda[i] = T[D][J + i];
                g += lambda[i] * rows[A[i]].a[D] / U;
            }
            if (g > 1e-11 && conflict(A, lambda))
                return false;
            for (int i = 0; i < D; i++) {
                double f = 0;
                for (int j = 0; j < J; j++)
                    f -= T[i][J + j] * rows[A[j]].a[D] / U;
                v[i] = f;
            }
            int next = -1;
            double best = max(g, 0.) + 1e-10;
            for (int i = 0; i < int(rows.size()); i++) {
                double e = rows[i].eval(v);
                if (e > best)
                    best = e, next = i;
            }
            if (next < 0)
                return true;
            int pivot = -1;
            double bound = 1e10;
            for (int i = 0; i < J; i++) {
                double e = lambda[i];
                for (int k = 0; k < D; k++)
                    e += T[k][J + i] * rows[next].a[k] / U;
                if (e > 1e-9 && lambda[i] < e * bound)
                    pivot = i, bound = lambda[i] / e;
            }
            if (pivot < 0)
                return true;
            A[pivot] = next;
        }
        return true;
    }
};
struct Core : LP {
    I grid;
    Local &G;
    vector<Rule> memo;
    int calls = 0, limit = 1000;
    struct Obs {
        Part rows;
        int state = 0;
    };
    struct Anchor {
        int j;
        bool X;
        map<int, Obs> data;
    };
    vector<Anchor> roots;
    void assumption(int i, I c, int j = 0, I e = 0) {
        Row r;
        r.a[i] += c;
        r.a[j] += e;
        rows.push_back(r);
    }
    Core(Local &group, int g) : grid(g), G(group) {}
    virtual int create(const Anchor &, int, Part &) = 0;
    bool learn(int idx, const Vec &v, Rule &out) {
        auto &anchor = roots[idx];
        vector<int> off;
        auto enabled = [&](int q) {
            Obs &obs = anchor.data[q];
            if (obs.state == 0)
                obs.state = create(anchor, q, obs.rows);
            if (obs.state < 0)
                return false;
            for (auto &r : obs.rows)
                if (r.eval(v) > 1e-8) {
                    off.push_back(q);
                    return false;
                }
            return true;
        };
        if (G.test(anchor.X, enabled))
            return false;
        vector<int> ban(G.col.size());
        for (int i : off)
            ban[i] = 1;
        auto possible = [&](int q) {
            auto it = anchor.data.find(q);
            return (it == anchor.data.end() || it->second.state >= 0) && !ban[q];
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
    bool dynamic(const Vec &v, Rule &out) {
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
        return false;
    }
    bool search() {
        if (++calls > limit)
            return true;
        Vec v{};
        if (!point(v))
            return false;
        for (auto &r : rows)
            if (r.eval(v) > 1e-8)
                return true;
        Rule r;
        if (!dynamic(v, r))
            return true;
        auto n = rows.size();
        for (auto &p : r) {
            rows.insert(rows.end(), p.begin(), p.end());
            bool ok = search();
            rows.resize(n);
            if (ok)
                return true;
        }
        return false;
    }
    // 两种坐标都逐一验证全部十二个面，移位版本的第零坐标恒为零。
    bool run() {
        for (int i = 0; i < D; i++)
            for (int s : {1, -1}) {
                Row r;
                r.a[i] = s * U;
                r.a[D] = U;
                rows.push_back(r);
                bool ok = search();
                rows.pop_back();
                if (ok)
                    return true;
            }
        return false;
    }
};
// 整数角附近。自由变量顺序是 z, Re τ, Im τ, α, β, ν，均除以最大绝对值。
struct Test : Core {
    int m, a, b, l;
    Test(Local &group, int mode, int a, int b, int l, int g, int side, int sa = 0, int sb = 0,
         int sl = 0)
        : Core(group, g), m(abs(mode)), a(a), b(b), l(l) {
        must(G.R == 7 && grid == 256 && !G.half && !G.D && !G.E);
        vector<int> X = m == 4 ? vector<int>{0, 1, 2, 3, 4}
                               : (mode < 0 ? vector<int>{-1, 0, 2, 3} : vector<int>{0, 1, 2, 3});
        assumption(0, -U);
        if (a + b == 2)
            assumption(3, -U, 4, -U);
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
        for (int j = m + 1; j <= 5; j++)
            roots.push_back({j, false, {}});
        for (int j : X) {
            // 由 |p_j−τ|≤1，τ 与 p_j 的内积非负。
            Row r;
            r.a[1] = -cs(2 * j * K);
            r.a[2] = -sn(2 * j * K);
            r.a[D] = -16;
            rows.push_back(r);
            roots.push_back({j, true, {}});
            apply(rows, j, true, 0, 0, 1);
        }
    }
    void apply(Part &L, int j, bool xp, int i, int v, int e) {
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
                    r.a[0] = cs(u * K);
                if (t == 3)
                    r.a[1] += cs(n * K), r.a[2] += sn(n * K);
                else
                    r.a[0] -= cs(n * K);
                r.a[3] = s * x * sn(K);
                r.a[4] = s * y * sn(K);
                r.a[5] = s * z * sn(K);
                r.a[6] = -((I(2) * U * f * (f + 3) + 7 * grid - 1) / (7 * grid) + 128);
                L.push_back(r);
            }
        }
    }
    int create(const Anchor &p, int q, Part &L) override {
        int j = p.j;
        bool xp = p.X;
        if (!xp) {
            int F = 12 - 2 * j;
            for (int r : G.col[q]) {
                auto [u, v] = G.xy[r / 2];
                int k = ((u * a - v * b) % 11 + 11) % 11;
                if (k > 0 && k < F)
                    return -1;
                if (k == 0) {
                    if ((u - v) % 6 || (u == v && u != 0 && a == b))
                        return -1;
                    for (int s : {-1, 1}) {
                        Row f;
                        f.a[3] = s * u * U;
                        f.a[4] = -s * v * U;
                        L.push_back(f);
                    }
                }
                if (k == F) {
                    Row f;
                    f.a[3] = -u * U;
                    f.a[4] = v * U;
                    L.push_back(f);
                }
            }
        }
        auto [u, v] = G.xy[q / 2];
        apply(L, j, xp, u, v, q % 2 ? -1 : 1);
        return 1;
    }
};
// 移位后的 X 放置为 −z+T+R_{θ−7}W。变量顺序为 0, Re T, Im T, α, β, ν。
struct Shift : Core {
    int forbid, side;
    I Zmid, Zrad;
    Shift(Local &group, int g, int side, int ban, int sl = 0, I lo = U / 2, I hi = 2 * U / 3)
        : Core(group, g), forbid(ban), side(side) {
        must(G.R == 3 && grid == 64 && !G.half && !G.D && !G.E);
        Zmid = (lo + hi) / 2;
        Zrad = (hi - lo + 1) / 2;
        assumption(0, U);
        assumption(0, -U);
        assumption(3, U);
        assumption(4, U);
        int t = 1 - 2 * side;
        assumption(3, t * U, 4, -t * U);
        if (sl)
            assumption(5, -sl * U);
        for (int j : {5, 4})
            roots.push_back({j, false, {}});
        for (int j : {4, -4, 5, -5}) {
            roots.push_back({j, true, {}});
            apply(rows, j, true, 0, 0, 1);
        }
    }
    void apply(Part &L, int j, bool xp, int i, int v, int e) {
        for (int t = 0; t < 4; t++) {
            int x = e * i + (t == 0), y = -e * v - (t == 1), z = (t == 3) - xp * e;
            if ((x + y) % 2)
                continue;
            int f = abs(x) + abs(y) + abs(z);
            for (int s : {-1, 1}) {
                int n = 2 * e * j + s;
                Row r;
                r.a[1] = ((t == 3) - xp) * cs(n * K);
                r.a[2] = ((t == 3) - xp * e) * sn(n * K);
                I h = s * sn(K) + mul(Zmid, sn(n * K));
                r.a[3] = h * x;
                r.a[4] = h * y;
                r.a[5] = h * z;
                r.a[6] = -((I(2) * U * f * (f + 3) + 7 * grid - 1) / (7 * grid) +
                           f * mul(Zrad, abs(sn(n * K))) + 256);
                L.push_back(r);
                if (!xp && t == 3 && i == 0 && v == 0 && e == 1 && j == 4) {
                    for (int k = 0; k < D; k++)
                        r.a[k] = -r.a[k];
                    L.push_back(r);
                }
            }
        }
    }
    bool positive(int i, int k) const {
        int c = side ? k : -i, d = k - i;
        return c >= 0 && d >= 0 && (c || d);
    }
    int create(const Anchor &p, int q, Part &L) override {
        int j = p.j;
        bool xp = p.X;
        auto [u, v] = G.xy[q / 2];
        if (!xp) {
            if (q == 1 || (q == 0 && j == 5))
                return -1;
            for (int r : G.col[q]) {
                auto [i, k] = G.xy[r / 2];
                if ((i - k) % 2 == 0) {
                    if (positive(i, k))
                        return -1;
                    Row f;
                    f.a[3] = i * U;
                    f.a[4] = -k * U;
                    L.push_back(f);
                }
            }
        } else {
            if (((j == 4 && forbid == 0) || (j == -4 && forbid == 3)) && q % 2 && u == 1 && v == 1)
                return -1;
            if (q % 2 == 0 && (u - v) % 2 == 0 && abs(j) == 4) {
                int s = j == 4 ? 1 : -1;
                if (positive(s * u, s * v))
                    return -1;
                Row f;
                f.a[3] = s * u * U;
                f.a[4] = -s * v * U;
                L.push_back(f);
            }
        }
        apply(L, j, xp, u, v, q % 2 ? -1 : 1);
        return 1;
    }
};
} // namespace Dual
