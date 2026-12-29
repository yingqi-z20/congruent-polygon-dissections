#pragma once
#include "../seventeen/logic.hpp"
#include <memory>
#include <numeric>
#include <set>
using Z = __int128;
constexpr I F = I(1) << 20, N = 19 * F;
inline I divfloor(I x, I d) {
    ck(d > 0);
    return x / d - int(x % d < 0);
}
inline I mod(I x, I d) {
    ck(d > 0);
    return x - d * divfloor(x, d);
}
inline Z mag(Z x) {
    return x < 0 ? -x : x;
}
inline Z gcdz(Z x, Z y) {
    while (y) {
        Z r = x % y;
        x = y;
        y = r;
    }
    return x;
}
inline I toI(Z x) {
    ck(mag(x) < (Z(1) << 57));
    return (I)x;
}
struct Ray {
    I x = 0, y = 0, h = 0;
    bool operator==(Ray q) const { return x == q.x && y == q.y && h == q.h; }
    bool operator<(Ray q) const { return tie(x, y, h) < tie(q.x, q.y, q.h); }
    explicit operator bool() const { return x || y || h; }
    Ray operator-() const { return {-x, -y, -h}; }
    Z dot(Ray q) const { return Z(x) * q.x + Z(y) * q.y + Z(h) * q.h; }
    Ray cross(Ray q) const {
        Z u = Z(y) * q.h - Z(h) * q.y, v = Z(h) * q.x - Z(x) * q.h, w = Z(x) * q.y - Z(y) * q.x;
        Z d = gcdz(gcdz(mag(u), mag(v)), mag(w));
        ck(d > 0);
        return {toI(u / d), toI(v / d), toI(w / d)};
    }
    Ray pos() const { return (x ? x : y ? y : h) < 0 ? -*this : *this; }
    Ray scaled() const {
        // 从以十九分之一周为一单位的参数直线，转到整周
        I u = x * 19, v = y * 19, d = gcd(gcd(u, v), h);
        ck(d > 0);
        return {u / d, v / d, h / d};
    }
};
struct Arc {
    I l = 0, r = 0;
    I mid() const { return (l + r) / 2; }
    I width() const { return r - l; }
    Arc operator-() const { return {-r, -l}; }
    Arc operator+(I z) const { return {l + z, r + z}; }
    Arc operator+(Arc a) const { return {l + a.l, r + a.r}; }
    Arc operator-(Arc a) const { return *this + (-a); }
    bool forbidden(I m) const {
        I k = mod(l + m, N);
        return k + width() <= 2 * m;
    }
};
struct Region {
    vector<Ray> v;
    static Region start() {
        // In the direct case the successive gaps are a < 19-a-b < b.
        if (DIRECT)
            return {{{0, 19, 2}, {19, 19, 3}, {0, 19, 1}}};
        return {{{0, 0, 1}, {19, 19, 2}, {0, 19, 1}}};
    }
    bool zero(Ray r) const {
        for (auto p : v)
            if (p.dot(r))
                return false;
        return true;
    }
    bool positive(Ray r) const {
        for (auto p : v)
            if (p.dot(r) > 0)
                return true;
        return false;
    }
    bool split(Ray r) const { return positive(r) && positive(-r); }
    int dim() const { return min(2, int(v.size()) - 1); }
    Ray line() const {
        ck(v.size() == 2);
        return v[0].cross(v[1]).pos();
    }
    Ray point() const {
        ck(v.size() == 1);
        auto p = v.front();
        I h = 19 * p.h, d = gcd(gcd(p.x, p.y), h);
        return {p.x / d, p.y / d, h / d};
    }
    bool valid() const {
        if (!dim()) {
            auto [a, b, h] = point();
            if (DIRECT)
                return h > 42 && h != 48 && h % 3 == 0 && a % 3 == b % 3 && a % 3 &&
                       (3*a)%h && (3*b)%h && (3*(a+b))%h;
            return h >= 18 && h % 6 == 0 && a % 6 == b % 6 && gcd(a, I(6)) == 1 && (3 * (a + b)) % h;
        }
        if (dim() == 1) {
            auto [a, b, c] = line().scaled();
            if ((a + b) % (DIRECT ? 3 : 6))
                return false;
            if (DIRECT && ((a == 3 && !b) || (!a && b == 3)) && (c == -1 || c == -2))
                return false;
            if (a == 3 && b == 3 && (c == -1 || c == -2))
                return false;
        }
        return true;
    }
    Local::Fold fold(int R) const {
        if (!dim()) {
            auto [a, b, h] = point();
            if (h <= (1 << 26))
                return {int(a), -int(b), int(h)};
        } else if (dim() == 1) {
            auto [a, b, c] = line().scaled();
            if (max(abs(a), abs(b)) <= (2 * R + 4)) {
                if (!a)
                    return {0, int(b), 0};
                return {int(a), -int(b), 0};
            }
        }
        return {};
    }
    Arc bounds(int a, int b) const {
        I lo = I(1) << 55, hi = -lo;
        for (auto [x, y, h] : v) {
            Z d = (Z(x) * a + Z(y) * b) * F;
            ck(mag(d) < (Z(1) << 62));
            I k = divfloor(I(d), h);
            lo = min(lo, k);
            hi = max(hi, k + I(d % h != 0));
        }
        ck(lo <= hi);
        return {lo, hi};
    }
    template <class Fn> void divide(Ray r, Fn fn) const {
        ck(split(r));
        Region A[3];
        auto push = [&](int idx, Ray p) {
            auto &u = A[idx].v;
            if (!u.empty() && (p == u.back() || p == u.front()))
                return;
            u.push_back(p);
        };
        Ray q = v.back();
        Z b = q.dot(r);
        for (auto p : v) {
            Z a = p.dot(r);
            if ((a < 0 && b > 0) || (a > 0 && b < 0)) {
                Ray m = p.cross(q).cross(r);
                if (m.h < 0)
                    m = -m;
                ck(m.h > 0 && m.dot(r) == 0);
                for (int i = 0; i < 3; i++)
                    push(i, m);
            }
            if (a <= 0)
                push(0, p);
            if (!a)
                push(1, p);
            if (a >= 0)
                push(2, p);
            q = p;
            b = a;
        }
        for (int i = 0; i < 3; i++) {
            ck(A[i].dim() == dim() - (i == 1));
            if (A[i].valid())
                fn(A[i], i - 1);
        }
    }
};
