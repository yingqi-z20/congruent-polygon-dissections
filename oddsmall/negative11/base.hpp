#pragma once
#include <algorithm>
#include <array>
#include <vector>
#include <cmath>
#include <map>
#include <unordered_map>
#include <stdexcept>
#include <numeric>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
using namespace std;
using I = int64_t;
using W = __int128_t;
// 角度整数的一个单位为 π/(11K)，投影系数的单位为 1/U。
constexpr I K = 69LL << 24, U = 1LL << 26;
void must(bool ok) {
    if (!ok)
        throw logic_error("bad certificate");
}
// 二十次 Taylor 和，最后舍入后的误差小于 2/U。
I cs(I j) {
    j %= 22 * K;
    if (j < 0)
        j = -j;
    if (j > 11 * K)
        j = 22 * K - j;
    if (j > 11 * K / 2)
        return -cs(11 * K - j);
    static unordered_map<I, I> cache;
    auto pos = cache.find(j);
    if (pos != cache.end())
        return pos->second;
    constexpr I M = 1LL << 39;
    I y = I(W(3141592653589793LL) * j * M / (W(11000000000000000LL) * K));
    I z = I(W(y) * y / M);
    I s = M, c = M;
    for (int k = 1; k <= 10; k++) {
        c = I(W(c) * z / (W(M) * (2 * k - 1) * (2 * k)));
        s += k % 2 ? -c : c;
    }
    return cache[j] = s / (M / U);
}
I sn(I j) { return cs(11 * K / 2 - j); }
I mul(I x, I y) { return I(W(x) * y / U); }
I down(I a, I b) {
    must(b > 0);
    return a < 0 ? (a + 1) / b - 1 : a / b;
}
struct Ang {
    I m, r;
    Ang operator-() const { return {-m, r}; }
    Ang operator+(Ang b) const { return {m + b.m, r + b.r}; }
    Ang operator-(Ang b) const { return *this + (-b); }
    Ang half() const {
        must(m % 2 == 0 && r % 2 == 0);
        return {m / 2, r / 2};
    }
    Ang mult(int x) const { return {m * x, r * abs(x)}; }
    I lo() const { return m - r; }
    I hi() const { return m + r; }
};
struct V {
    double x, y, z;
    V operator-(V b) const { return {x - b.x, y - b.y, z - b.z}; }
    V operator+(V b) const { return {x + b.x, y + b.y, z + b.z}; }
    V operator*(double c) const { return {x * c, y * c, z * c}; }
    double dot(V b) const { return x * b.x + y * b.y + z * b.z; }
    V cross(V b) const { return {y * b.z - z * b.y, z * b.x - x * b.z, x * b.y - y * b.x}; }
};
// x Re τ + y Im τ + z (−c) + d ≤ 0，四个系数都放大 U 倍。
struct Row {
    I x, y, z, d;
    V normal() const { return {double(x) / U, double(y) / U, double(z) / U}; }
    double eval(V v) const { return (x * v.x + y * v.y + z * v.z + d) / U; }
};
using Part = vector<Row>;
// Part 内各行同时成立。Rule 内至少一个 Part 成立。
using Rule = vector<Part>;
struct LP {
    Part rows;
    vector<Rule> rules;
    bool impossible = false;
    int calls = 0, limit = 200;
    LP() {
        rows.reserve(800);
        rules.reserve(25);
        // 以 |Re τ|, |Im τ| ≤ 2，0 ≤ −c ≤ 1 给出起始单纯形。
        for (int a : {1, -1})
            for (int b : {1, -1})
                rows.push_back({a * U, b * U, a * b * U, -5 * U});
    }
    void add(Rule q) {
        if (q.empty())
            impossible = true;
        else if (q.size() == 1)
            append(q[0]);
        else
            rules.push_back(std::move(q));
    }
    void append(const Part &p) { rows.insert(rows.end(), p.begin(), p.end()); }
    // 唯一据以判空的是下面的整数不等式。浮点消元只提出行号和乘数。
    bool conflict(array<int, 4> A, array<double, 4> lamb) const {
        W x = 0, y = 0, z = 0, d = 0;
        for (int i = 0; i < 4; i++) {
            double t = lamb[i];
            if (!(t >= -.1 && t <= 1.1))
                return false;
            auto r = rows[A[i]];
            I w = max<I>(0, llround(t * (1LL << 40)));
            x += W(r.x) * w;
            y += W(r.y) * w;
            z += W(r.z) * w;
            d += W(r.d) * w;
        }
        auto mag = [](W a) { return a < 0 ? -a : a; };
        return d > 2 * mag(x) + 2 * mag(y) + mag(z);
    }
    bool point(V &v) {
        array<int, 4> A = {0, 1, 2, 3};
        for (int iter = 0; iter < 80; iter++) {
            auto r = rows[A[0]];
            V d = r.normal(), a = rows[A[1]].normal() - d, b = rows[A[2]].normal() - d,
              c = rows[A[3]].normal() - d;
            V x = b.cross(c), y = c.cross(a), z = a.cross(b);
            double det = x.dot(a);
            if (abs(det) < 1e-14) {
                v = {};
                return true;
            }
            v = (x * double(r.d - rows[A[1]].d) + y * double(r.d - rows[A[2]].d) +
                 z * double(r.d - rows[A[3]].d)) *
                (1. / (U * det));
            double g = r.eval(v);
            auto parts = [&](V w) {
                double i = x.dot(w) / det, j = y.dot(w) / det, k = z.dot(w) / det;
                return array<double, 4>{1 - i - j - k, i, j, k};
            };
            auto lambda = parts(d * (-1));
            if (g > 1e-11 && conflict(A, lambda))
                return false;
            double best = max(0., g) + 1e-10;
            int next = -1;
            for (int i = 4; i < int(rows.size()); i++) {
                double e = rows[i].eval(v);
                if (e > best)
                    best = e, next = i;
            }
            if (next < 0)
                return true;
            auto dir = parts(rows[next].normal() - d);
            double bound = 1e20;
            int pivot = -1;
            for (int i = 0; i < 4; i++)
                if (dir[i] > 1e-10 && lambda[i] < bound * dir[i])
                    bound = lambda[i] / dir[i], pivot = i;
            if (pivot < 0)
                return true;
            A[pivot] = next;
        }
        return true;
    }
    virtual bool dynamic(V, Rule &) { return false; }
    // 返回 true 表示尚未排除。任何超限都交给上层细分。
    bool search(unsigned done = 0) {
        if (impossible)
            return false;
        if (++calls > limit)
            return true;
        V v{};
        if (!point(v))
            return false;
        double top = 0;
        for (auto &r : rows)
            top = max(top, r.eval(v));
        if (top > 1e-8)
            return true;
        int select = -1;
        double best = 1e-9;
        must(rules.size() < 30);
        for (int j = 0; j < int(rules.size()); j++)
            if (!(done >> j & 1)) {
                double value = 1e10;
                for (auto &p : rules[j]) {
                    double gap = -1e10;
                    for (auto &r : p)
                        gap = max(gap, r.eval(v));
                    value = min(value, gap);
                    if (value <= best)
                        break;
                }
                if (value > best)
                    best = value, select = j;
            }
        Rule learned;
        if (select < 0 && !dynamic(v, learned))
            return true;
        auto base = rows.size();
        for (auto &p : (select < 0 ? learned : rules[select])) {
            append(p);
            bool ok = search(select < 0 ? done : (done | (1u << select)));
            rows.resize(base);
            if (ok)
                return true;
        }
        return false;
    }
};
