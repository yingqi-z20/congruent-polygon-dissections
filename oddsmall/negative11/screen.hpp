#pragma once
#include "local.hpp"
namespace Screen {
constexpr I S = 256, N = 11 * S;
void guard(bool ok) {
    if (!ok)
        throw logic_error("guard");
}
// 点为 (x/h,y/h)，半平面为 x X + y Y + h ≥ 0。
struct P {
    I x, y, h;
    bool operator==(P other) const { return x == other.x && y == other.y && h == other.h; }
};
using Region = vector<P>;
W gcdw(W x, W y) {
    if (x < 0)
        x = -x;
    if (y < 0)
        y = -y;
    while (y) {
        W r = x % y;
        x = y;
        y = r;
    }
    return x;
}
P hom(W x, W y, W h) {
    W d = gcdw(gcdw(x, y), h);
    guard(d > 0);
    x /= d;
    y /= d;
    h /= d;
    guard(-10000000000LL <= x && x <= 10000000000LL && -10000000000LL <= y && y <= 10000000000LL &&
          -10000000000LL <= h && h <= 10000000000LL);
    return {I(x), I(y), I(h)};
}
P line(P a, P b) {
    return hom(W(a.y) * b.h - W(b.y) * a.h, W(a.h) * b.x - W(b.h) * a.x,
               W(a.x) * b.y - W(b.x) * a.y);
}
W dot(P p, P r) { return W(p.x) * r.x + W(p.y) * r.y + W(p.h) * r.h; }
P neg(P p) { return {-p.x, -p.y, -p.h}; }
Region clip(const Region &v, P r) {
    if (v.empty())
        return {};
    Region z;
    P q = v.back();
    W b = dot(q, r);
    auto push = [&](P w) {
        if (find(z.begin(), z.end(), w) == z.end())
            z.push_back(w);
    };
    for (P p : v) {
        W a = dot(p, r);
        if ((a < 0 && b > 0) || (a > 0 && b < 0)) {
            int s = a > 0 ? 1 : -1;
            push(hom(s * (a * q.x - b * p.x), s * (a * q.y - b * p.y), s * (a * q.h - b * p.h)));
        }
        if (a >= 0)
            push(p);
        q = p;
        b = a;
    }
    return z;
}
// 一维和零维的边界也在搜索中，只有已知不可能的线和点可排除。
bool valid(const Region &v, bool half) {
    if (v.empty())
        return false;
    for (P r : vector<P>{{1, 0, 0}, {-1, 1, 0}, {-1, -1, 11}, {1, -1, 9}, {0, 1, -2}}) {
        bool strict = false;
        for (P p : v)
            if (dot(p, r) > 0)
                strict = true;
        if (!strict)
            return false;
    }
    if (v.size() == 1) {
        auto [x, y, w] = v[0];
        I d = gcd(gcd(x, y), 11 * w);
        I h = 11 * w / d, a = x / d, b = y / d;
        return h >= 18 && h % 6 == 0 && a % 6 * (b % 6) % 6 == 5 && 3 * (b - a) % h != 0 &&
               (half || 2 * a + 2 * b != h);
    }
    P r = line(v[0], v[1]);
    for (P p : v)
        if (dot(p, r) != 0)
            return true;
    if ((r.x - r.y) % 6)
        return false;
    if (r.x < 0)
        r = neg(r);
    return !(r == P{3, -3, 11} || r == P{3, -3, 22} || (!half && r == P{2, 2, -11}));
}
using Arc = pair<I, I>;
struct Profile {
    vector<Arc> yes, no;
    vector<int> banned;
    Profile(int n, const vector<Arc> &y) : yes(y), banned(n) {
        I l = 0;
        for (auto [a, b] : yes) {
            guard(0 <= a && a <= b && b <= N && a >= l);
            if (a > l)
                no.push_back({l, a});
            l = b;
        }
        if (l < N)
            no.push_back({l, N});
    }
};
I flo(I x, I h) {
    guard(h > 0);
    return x < 0 ? (x + 1) / h - 1 : x / h;
}
struct Range {
    I a = INT64_MAX, b = INT64_MIN, c = INT64_MAX, d = INT64_MIN;
    Range(const Region &v, int i, int j) {
        for (P p : v) {
            I t = (i * p.x + j * p.y) * S;
            a = min(a, flo(t, p.h));
            b = max(b, -flo(-t, p.h));
            c = min(c, -flo(-t, p.h));
            d = max(d, flo(t, p.h));
        }
    }
    int state(const Profile &p) const {
        for (I k = flo(a, N); k <= flo(b, N); k++)
            for (auto [l, h] : p.yes) {
                l += k * N;
                h += k * N;
                if (l <= a && h >= b)
                    return 1;
                if (l <= d && h >= c)
                    return 2;
            }
        return 0;
    }
};
struct Check : Local {
    vector<Profile> profiles;
    I nodes = 0, visits = 0, remainders = 0, total = 0;
    vector<Region> passed;
    Check(int r = 6, bool h = false) : Local(r, h) { budget = 600; }
    // -1 表示无局部赋值，n 表示本轮不再分割，其他值为待分割的角位。
    template <class F> int run(F check) {
        vector<int> state(n, -1);
        auto at = [&](int u) {
            if (state[u] < 0)
                state[u] = check(u);
            return state[u];
        };
        bool ok = Local::test(false, [&](int q) {
            for (int r : col[q])
                if (!at(r / 2))
                    return false;
            return true;
        });
        if (!ok)
            return -1;
        int pick = n;
        if (deep < 0) {
            for (int i = 0; i < n; i++)
                if (at(i) == 2) {
                    pick = i;
                    break;
                }
            if (pick == n && budget < 50000) {
                int save = budget;
                budget = 50000;
                pick = run(check);
                budget = save;
            }
        } else
            for (int d = 0; d < deep; d++)
                for (int r : col[chosen[d]])
                    if (at(r / 2) == 2)
                        pick = min(pick, r / 2);
        return pick;
    }
    void visit(const Region &v) {
        if (!valid(v, half))
            return;
        ++nodes;
        int pick = n, which = -1;
        for (int step = 0; step < int(profiles.size()); step++) {
            Profile &F = profiles[step];
            int s = run([&](int i) {
                if (F.banned[i])
                    return 0;
                auto [u, w] = xy[i];
                return Range(v, u, w).state(F);
            });
            visits += visited;
            if (s < 0)
                return;
            if (s < pick)
                pick = s, which = step;
        }
        if (which < 0) {
            ++remainders;
            passed.push_back(v);
            return;
        }
        auto [u, w] = xy[pick];
        Profile &F = profiles[which];
        Range r(v, u, w);
        // 补集也取闭包，边界上允许使用此角位的解由第一部分覆盖。
        for (bool ban : {false, true}) {
            if (ban)
                ++F.banned[pick];
            for (I k = flo(r.a, N); k <= flo(r.b, N); k++)
                for (auto [a, b] : (ban ? F.no : F.yes)) {
                    a += k * N;
                    b += k * N;
                    if (a > r.d || b < r.c)
                        continue;
                    auto cut = clip(clip(v, {S * u, S * w, -a}), {-S * u, -S * w, b});
                    visit(cut);
                }
            if (ban)
                --F.banned[pick];
        }
    }
    void test(vector<P> more = {}) {
        Region v =
            half ? Region{{0, 11, 2}, {11, 11, 4}} : Region{{0, 0, 1}, {11, 11, 2}, {0, 11, 1}};
        v = clip(clip(v, {1, -1, 9}), {0, 1, -2});
        for (P r : more)
            v = clip(v, r);
        nodes = visits = remainders = 0;
        visit(v);
    }
};
} // namespace Screen
namespace Screen {
// 母图顶点上的前向空隙、反向小角切线和全体母图投影。
vector<Arc> support(int j, I lo, I hi) {
    const int F = 12 - 2 * j;
    I B = 0;
    for (I i = 0; i <= S; i++) {
        I t = i * K / S;
        if (sn(K - t) > mul(hi, sn(F * K - t)) + 32)
            B = i;
    }
    vector<Arc> out = {{0, 0}};
    for (I a = F * S; a < N - B; a++) {
        bool ban = false;
        for (int n = 1; n < 22; n += 2) {
            bool high = true;
            for (I i : {a, a + 1}) {
                I g = (2 * i) * K / S - n * K;
                I t = cs(2 * j * K + g) - cs(K), v = cs(g) - cs(n * K);
                if (t + mul(v, v > 0 ? lo : hi) <= 32) {
                    high = false;
                    break;
                }
            }
            if (high) {
                ban = true;
                break;
            }
        }
        if (!ban) {
            if (out.back().second == a)
                out.back().second++;
            else
                out.push_back({a, a + 1});
        }
    }
    return out;
}
// 由一条长弦的端点原像推出正向空隙。
I gap(int m, I lo) {
    I r = sn(m * K);
    for (I a = 0; a < 11 * S / 2; a++) {
        bool ban = false;
        for (int n : {0, 2, 4}) {
            bool high = true;
            for (I i : {a, a + 1})
                if (mul(lo, cs(n * K)) + mul(r, cs(i * K / S - n * K)) <= cs(K) + 32)
                    high = false;
            if (high) {
                ban = true;
                break;
            }
        }
        if (!ban)
            return a;
    }
    return 11 * S / 2;
}
struct Piece {
    Region v;
    I lo, hi;
};
struct Scan : Check {
    map<pair<I, I>, vector<Piece>> store;
    int m, grid, steps;
    I allnodes = 0, allvisits = 0, allpieces = 0;
    Scan(int m, int r, bool h, int grid, int steps) : Check(r, h), m(m), grid(grid), steps(steps) {}
    void put(const Region &v, I lo, I hi) {
        Range aa(v, 1, 0), bb(v, 0, -1);
        I size = S / grid;
        for (I x = flo(aa.a, size); x <= flo(aa.b, size); x++)
            for (I y = flo(N + bb.a, size); y <= flo(N + bb.b, size); y++) {
                const auto u = clip(clip(clip(clip(v, {grid, 0, -x}), {-grid, 0, x + 1}),
                                         {0, -grid, 11 * grid - y}),
                                    {0, grid, -11 * grid + y + 1});
                if (!valid(u, half))
                    continue;
                store[{x, y}].push_back({u, lo, hi});
            }
    }
    void run() {
        must(S % grid == 0 && U % steps == 0);
        for (int i = 0; i < steps; i++) {
            I lo = i * U / steps, hi = (i + 1) * U / steps;
            if (lo > cs((m == 3 ? 3 : 4) * K) + 4)
                break;
            profiles.clear();
            I g = gap(m == 3 ? 3 : 4, lo);
            if (g >= (abs(m) == 3 ? 4 : 2) * S)
                profiles.emplace_back(n, vector<Arc>{{0, 0}, {g, N}});
            profiles.emplace_back(n, support(5, lo, hi));
            if (abs(m) == 3)
                profiles.emplace_back(n, support(4, lo, hi));
            auto testRegion = [&](vector<P> extra) {
                passed.clear();
                test(extra);
                allnodes += nodes;
                allvisits += visits;
                allpieces += remainders;
                for (auto &v : passed)
                    put(v, lo, hi);
            };
            if (abs(m) == 3) {
                testRegion({{0, 1, -4}, {0, -1, 7}});
                testRegion({{-23, 23, 56 - 23 * 11}});
            } else
                testRegion({});
        }
    }
};
} // namespace Screen
