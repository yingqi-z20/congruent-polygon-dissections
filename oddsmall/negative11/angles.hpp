#pragma once
#include "base.hpp"
// pts 为若干 (a,b) 有理角多边形的全部顶点，在同一角度盒内复用线性界。
struct Geo {
    vector<array<I, 3>> pts;
    map<pair<int, int>, Ang> cache;
    // 计算 u a − v b 的有保证外包区间，端点均为 8 的倍数。
    Ang value(int u, int v) {
        auto h = make_pair(u, v);
        auto it = cache.find(h);
        if (it != cache.end())
            return it->second;
        I lo = INT64_MAX, hi = INT64_MIN;
        for (auto [x, y, w] : pts) {
            W n = W(u * x - v * y) * 2 * K;
            I t = I(n / (8 * w)) * 8;
            W b = n - W(t) * w;
            lo = min(lo, t - (b < 0 ? 8 : 0));
            hi = max(hi, t + (b > 0 ? 8 : 0));
        }
        must(lo <= hi);
        return cache[h] = Ang{(lo + hi) / 2, (hi - lo) / 2};
    }
    // 若所有顶点在同一条有理直线上，提取 u a − v b ∈ 11ℤ。
    pair<int, int> relation() {
        if (pts.size() < 2)
            return {};
        auto [x, y, w] = pts[0];
        auto [a, b, c] = pts[1];
        W u = W(y) * c - W(b) * w, v = W(x) * c - W(a) * w, r = W(x) * b - W(y) * a;
        if (!u && !v)
            return {};
        for (auto [i, j, k] : pts)
            if (u * i - v * j + r * k)
                return {};
        auto gcd = [](W a, W b) {
            if (a < 0)
                a = -a;
            if (b < 0)
                b = -b;
            while (b) {
                W z = a % b;
                a = b;
                b = z;
            }
            return a;
        };
        W n = gcd(gcd(u * 11, v * 11), r);
        u = 11 * u / n;
        v = 11 * v / n;
        if (u < -18 || u > 18 || v < -18 || v > 18)
            return {};
        return {int(u), int(v)};
    }
};
