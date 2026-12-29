#pragma once
#include "angles.hpp"
// 平移参数 (c,r,s)。每个不等式 x c+y r+z s <= v。
// 三维运算全部用齐次整数，候选分割的优先级可以用浮点数。
constexpr I U = I(1) << 27, SLACK = 256;
struct Cut {
    I x, y, z, v;
    Cut operator-() const { return {-x, -y, -z, -v}; }
    Cut operator+(I k) const { return {x, y, z, v + k}; }
    I m() const { return abs(x) + 3 * abs(y) + 3 * abs(z); }
    void bound() const { ck(max({abs(x), abs(y), abs(z)}) <= 4 * U && abs(v) <= 40 * U); }
};
inline Z det3(I a, I b, I c, I d, I e, I f, I g, I h, I i) {
    return Z(a) * (e * i - f * h) - Z(b) * (d * i - f * g) + Z(c) * (d * h - e * g);
}
constexpr I W = I(1) << 26;
struct Point {
    I a, b, c;
    Z x, y, z, h;
    array<int, 3> on;
    I approx(Cut p) const { return a * p.x + b * p.y + c * p.z - W * p.v; }
    Z scale(Cut p) const { return x * p.x + y * p.y + z * p.z - h * p.v; }
    Point(const vector<Cut> &planes, array<int, 3> tri) : on(tri) {
        auto a = planes[on[0]], b = planes[on[1]], c = planes[on[2]];
        h = det3(a.x, a.y, a.z, b.x, b.y, b.z, c.x, c.y, c.z);
        x = det3(a.v, a.y, a.z, b.v, b.y, b.z, c.v, c.y, c.z);
        y = det3(a.x, a.v, a.z, b.x, b.v, b.z, c.x, c.v, c.z);
        z = det3(a.x, a.y, a.v, b.x, b.y, b.v, c.x, c.y, c.v);
        if (h < 0)
            x = -x, y = -y, z = -z, h = -h;
        ck(h > 0 && 0 <= x && x <= h && mag(y) <= 3 * h && mag(z) <= 3 * h);
        this->a = I(x * W / h);
        this->b = I(y * W / h);
        this->c = I(z * W / h);
    }
};
// 有界简单多面体。每次通过向外最多放宽 256 个整数单位，避免平面恰过旧顶点。
struct Poly {
    vector<Cut> planes;
    vector<Point> V;
    Poly() {
        planes = {{-1, 0, 0, 0}, {1, 0, 0, 1}, {0, -1, 0, 3}, {0, 1, 0, 3}, {0, 0, -1, 3}, {0, 0, 1, 3}};
        for (int i = 0; i < 8; i++)
            V.emplace_back(planes, array<int, 3>{i & 1, 2 + ((i >> 1) & 1), 4 + (i >> 2)});
    }
    bool clip(Cut p) {
        p.bound();
        bool done = true;
        I eps = abs(p.x) + abs(p.y) + abs(p.z);
        for (auto &v : V)
            if (v.approx(p) >= -eps) {
                done = false;
                break;
            }
        if (done)
            return true;
        vector<Point> yes;
        vector<int> no;
        for (int k = 0;; k++) {
            ck(k <= SLACK);
            yes.clear();
            no.clear();
            bool zero = false;
            for (int i = 0; i < int(V.size()); i++) {
                Z d = V[i].scale(p);
                if (!d) {
                    zero = true;
                    break;
                }
                if (d > 0)
                    no.push_back(i);
                else
                    yes.push_back(V[i]);
            }
            if (!zero)
                break;
            p.v++;
        }
        if (no.empty())
            return true;
        if (yes.empty())
            return false;
        p.bound();
        int n = yes.size(), pn = planes.size();
        planes.push_back(p);
        for (int i : no)
            for (int j = 0; j < n; j++) {
                array<int, 3> a;
                int k = 0;
                for (int u : V[i].on)
                    for (int v : yes[j].on)
                        if (u == v)
                            a[k++] = u;
                ck(k < 3);
                if (k == 2) {
                    a[2] = pn;
                    yes.emplace_back(planes, a);
                }
            }
        ck(int(yes.size()) >= n + 3);
        V.swap(yes);
        return true;
    }
    // 返回全部顶点严格违反、全部顶点至多违反 SLACK、或需要继续分割
    pair<I, I> range(Cut p) const {
        p.bound();
        I eps = abs(p.x) + abs(p.y) + abs(p.z);
        I l = I(1) << 62, r = -l;
        for (auto &v : V) {
            I w = v.approx(p);
            l = min(l, w);
            r = max(r, w);
        }
        return {l - eps, r + eps};
    }
    int state(Cut p, double &score) const {
        auto [l, r] = range(p);
        if (l > 0)
            return -1;
        if (r <= SLACK * W)
            return 1;
        score = double(r) / double(r - l + SLACK * W);
        return 0;
    }
};
