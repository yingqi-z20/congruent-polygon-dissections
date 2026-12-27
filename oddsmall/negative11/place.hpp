#pragma once
#include "base.hpp"
// m 是 X 必接触的最大顶点下标。mode=−3 还要求接触 p_{−1}。
struct Mx : LP {
    int m;
    Ang a, b, u, d, q, ang[4];
    I cm, sm, h, zmin;
    vector<int> X;
    Mx(int mode, Ang a, Ang b, Ang u, I low = 0, I high = U)
        : m(abs(mode)), a(a), b(b), u(u), d(a + b), q(a - b - u - u), cm(cs(m * K)), sm(sn(m * K)),
          h(cs(K)), zmin(low) {
        must(m == 3 || m == 4);
        ang[0] = a;
        ang[1] = -b;
        ang[2] = {};
        ang[3] = u;
        X = m == 4 ? vector<int>{0, 1, 2, 3, 4}
                   : (mode < 0 ? vector<int>{-1, 0, 2, 3} : vector<int>{0, 1, 2, 3});
        rows.push_back({0, 0, -U, low});
        rows.push_back({0, 0, U, -high});
        rows.push_back({0, 0, U, -cm - 4});
        rows.push_back({-cm, -sm, 0, -16});
        rows.push_back({cm, sm, 0, -2 * cm - 16});
        for (int n = 0; n < 22; n++) {
            I e = -U;
            for (int i : X)
                e = max(e, cs((n - 2 * i) * K));
            I co = cs(n * K), si = sn(n * K);
            for (int z : {0, 1, 2}) {
                I f = cs(z * K), g = sn(z * K);
                rows.push_back({-mul(co, f), -mul(si, f), g, mul(e, f) - U - 48});
            }
        }
    }
    // 把一个角度区间的必要投影不等式加到 L。源 3 是 X，目标 −1 表示弦。
    // 第一种误差界使用旋转向量长度 ≤1，另一种分开估计正弦项和位移。
    void constraint(Part &L, Ang theta, int j, int e, int src, int dst, I n) {
        I k = theta.m - n, g = 2 * j * e * K + k;
        I c = cs(k), s = sn(k);
        I x = src == 3 ? -c : 0, y = src == 3 ? e * s : 0, z = src == 3 ? 0 : c;
        if (dst == 3)
            x += cs(n), y += sn(n);
        else if (dst >= 0)
            z -= cs(n);
        I d0 = cs(g) - (dst < 0 ? 0 : h);
        I r = I((2 * W(theta.r) * U + 7 * K - 1) / (7 * K));
        if (r > 2 * U)
            return;
        if (r > U / 5)
            L.push_back({x, y, z, d0 - r - 64});
        I error = mul(r, abs(sn(g)) + r / 2) + 128;
        if (src == 3)
            x -= mul(cm, (4 * r + 2) / 3), y -= mul(sm, (4 * r + 2) / 3);
        else
            z -= r;
        L.push_back({x, y, z, d0 - error});
    }
    // 只取名义顶点附近的三条母图法向，少用法向不会导致误排。
    void all(Part &L, int j, int src, Ang ell = {}, int e = 1, bool primary = false) {
        for (int t = 0; t < 4; t++) {
            if (primary && src == t)
                continue;
            Ang theta = (ell - ang[src]).mult(e) + ang[t];
            I k = down(2 * j * e * K + theta.m, 2 * K);
            for (int i = -1; i <= 1; i++)
                constraint(L, theta, j, e, src, t, (2 * (k + i) + 1) * K);
        }
    }
    void chord(Part &L, int j, Ang ell, int s) {
        Ang theta = ell.half() + Ang{s * 11 * K / 2, 0};
        for (int t : {-1, 1})
            constraint(L, theta, j, 1, 3, -1, (2 * j + t) * K);
    }
    void baseX() {
        for (int j : X)
            all(rows, j, 3, {}, 1, true);
    }
    bool small(Ang t) const {
        I v = t.m - 22 * K * down(t.m + 11 * K, 22 * K);
        return abs(v) + t.r <= 2 * K;
    }
    // Y 顶点的正行或负行必须选择三个源中的一个。
    void root(int j, int side) {
        int F = 12 - 2 * j;
        Rule out;
        auto order = [](int k) { return k == 0 ? 1 : (k == 1 ? -1 : 0); };
        for (int s = 0; s < 3; s++) {
            int sigma = side * (s == 2 ? -1 : 1);
            bool ok = true;
            Part L;
            for (int t = 0; t < 3; t++)
                if (t != s) {
                    Ang w = (ang[t] - ang[s]).mult(sigma);
                    if ((order(t) - order(s)) * sigma < 0)
                        w.m += 22 * K;
                    if (w.hi() < 2 * F * K)
                        ok = false;
                    I l = 22 * K - w.lo();
                    if (l >= 0 && l < 2 * K) {
                        must(l % 2 == 0);
                        I h = l / 2;
                        L.push_back({0, 0, -sn(F * K - h), sn(K - h) - 32});
                    }
                }
            for (int i : X)
                if (small(Ang{2 * (j * sigma - i) * K, 0} + u - ang[s])) {
                    if (i == 2 || (i == 1 && (m == 4 || zmin > cs(4 * K) + 4)) ||
                        (i == 3 && m == 3 && zmin > cs(5 * K) + 4))
                        ok = false;
                    auto old = L.size();
                    constraint(L, u - ang[s], j * sigma, 1, s, 3, (2 * i + 11) * K);
                    for (auto k = old; k < L.size(); k++)
                        L[k].d += h + U - 16;
                }
            if (ok) {
                all(L, j * sigma, s, {}, 1, true);
                out.push_back(std::move(L));
            }
        }
        add(std::move(out));
    }
    // X 顶点原像必须满足第零号正行和定理 37 的四种列选择之一。
    void marks(int j) {
        Rule root;
        for (int s = 0; s < 3; s++) {
            Ang ell = s == 0 ? -a : (s == 1 ? b : Ang{});
            Part L;
            all(L, j, 3, ell, s == 2 ? -1 : 1);
            if (s < 2)
                chord(L, j, ell, s == 0 ? -1 : 1);
            root.push_back(std::move(L));
        }
        add(std::move(root));
        Rule choices;
        for (int i = 0; i < 4; i++) {
            Part L;
            if (i == 3)
                all(L, j, 3, a - b, -1);
            if (i == 0 || i == 1)
                all(L, j, 3, a + a, -1);
            if (i == 0 || i == 2)
                all(L, j, 3, -b - b, -1);
            if (i == 1) {
                all(L, j, 3, -b);
                chord(L, j, -b, -1);
            }
            if (i == 2) {
                all(L, j, 3, a);
                chord(L, j, a, 1);
            }
            choices.push_back(std::move(L));
        }
        add(std::move(choices));
    }
    bool probe() {
        baseX();
        V v{};
        if (!point(v))
            return false;
        for (int i = m + 1; i <= 5; i++)
            for (int s : {-1, 1})
                root(i, s);
        if (!search())
            return false;
        // 两个顶点若反射列的法向弧重叠，至少一个不能选第三号。
        vector<Rule> noB;
        for (int j : X) {
            marks(j);
            must(rules.back().size() == 4);
            noB.push_back(Rule(rules.back().begin(), rules.back().begin() + 3));
        }
        for (int i = 0; i < int(X.size()); i++)
            for (int j = i + 1; j < int(X.size()); j++)
                if (small(q + Ang{2 * (X[i] + X[j]) * K, 0})) {
                    Rule r = noB[i];
                    r.insert(r.end(), noB[j].begin(), noB[j].end());
                    add(std::move(r));
                }
        return search();
    }
};
