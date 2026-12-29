#pragma once
#include "poly.hpp"
// 距离角度单位为多边形的一步的 1/F。函数返回 U 倍余弦，误差小于 2。
inline I co(I j) {
    static int table[N / 4 + 1]{};
    j = mod(j, N);
    if (j > N / 2)
        j = N - j;
    if (j > N / 4)
        return -co(N / 2 - j);
    if (table[j])
        return table[j];
    constexpr I M = I(1) << 40;
    I x = I(Z(3141592653589793LL) * 2 * j * M / (Z(1000000000000000LL) * N));
    I y = I(Z(x) * x / M), s = M, c = M;
    for (int k = 1; k <= 10; k++) {
        c = I(Z(c) * y / (Z(M) * (2 * k - 1) * (2 * k)));
        s += (k % 2 ? -c : c);
    }
    return table[j] = int(s / (M / U));
}
inline I sn(I j) {
    return co(N / 4 - j);
}
inline I delta(I r) {
    ck(0 <= r && r <= N);
    return (r * (U / F) * 37 + 99) / 100;
}
inline I H() {
    return co(F / 2);
}
struct Test {
    Cut p, d;
    I h;
    // 用弦上的仿射上界代替角导数的绝对值。
    Cut relax(const Poly &D) const {
        ck(h >= 0 && h <= U);
        if (!h)
            return p + 64;
        auto [lo, hi] = D.range(d);
        I l = lo / W - 1, r = hi / W + 1;
        ck(r > l);
        I a = 1, b = 1;
        Z c = 0;
        if (l < 0 && r > 0) {
            a = l + r;
            b = r - l;
            c = -2 * Z(l) * r;
        }
        if (r <= 0)
            a = -1;
        auto q = [&](I x) { return I((Z(h) * a * x) / (Z(b) * U)); };
        Cut k{p.x - q(d.x), p.y - q(d.y), p.z - q(d.z),
              p.v - q(d.v) + I((h * c) / (Z(b) * U)) + h * h / U + 128};
        k.bound();
        return k;
    }
    Cut rough() const { return p + (2 * h + 64); }
};
