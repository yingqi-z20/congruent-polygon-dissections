#include "screen.hpp"
#include "occupancy.hpp"
#include "normalize.hpp"
#include <iostream>
using Bands = vector<I>;
using Layer = vector<Screen::Piece>;
struct Bound {
    I lo = INT64_MAX, hi = INT64_MIN;
    void put(I x, I h) {
        I l = I(W(x) * 2 * K / (8 * h)) * 8;
        lo = min(lo, l);
        hi = max(hi, l + (W(l) * h == W(x) * 2 * K ? 0 : 8));
    }
    Ang get() const { return {(lo + hi) / 2, (hi - lo) / 2}; }
};
struct Tree {
    Local G;
    int m, side, levels;
    I boxes[8] = {}, total[8] = {}, keeps[8] = {}, cap[8] = {}, calls[8] = {};
    I remain = 0, shift = 0;
    int limit = 8, LPcap = 250, dual = 0, partial = 0;
    bool integerTest(Ang x, Ang y, Ang u) {
        int a = int((x.m + K) / (2 * K)), b = int((y.m + K) / (2 * K)),
            l = int((u.m + K) / (2 * K));
        auto gap = [](Ang v, int t) { return abs(v.m - 2 * t * K) + v.r; };
        if (max({gap(x, a), gap(y, b), gap(u, l)}) > K / 128)
            return false;
        auto sign = [](Ang v, int t) {
            return int(v.lo() >= 2 * t * K) - int(v.hi() <= 2 * t * K);
        };
        must(G.R == 7 && !G.half);
        Dual::Test test(G, m, a, b, l, 256, side, sign(x, a), sign(y, b), sign(u, l));
        test.limit = 1500;
        bool ok = test.run();
        if (ok) {
            Dual::Test retry(G, m, a, b, l, 256, side);
            retry.limit = 800;
            ok = retry.run();
        }
        if (ok)
            partial++;
        else
            dual++;
        return !ok;
    }
    Tree(int m, bool half, int side) : G(7, half), m(m), side(side), levels(7) { G.budget = 350; }
    void go(I i, I j, I grid, const Layer &input, const Bands &bands, int level) {
        if (input.empty())
            return;
        boxes[level]++;
        I low = U, high = 0;
        Bound a, b;
        for (const auto &p : input) {
            low = min(low, p.lo);
            high = max(high, p.hi);
            for (auto [x, y, w] : p.v) {
                a.put(x, w);
                b.put(11 * w - y, w);
            }
        }
        Ang x = side ? b.get() : a.get(), y = side ? a.get() : b.get();
        Geo geo;
        for (auto &r : input)
            for (auto [x, y, w] : r.v) {
                I a = side ? 11 * w - y : x, b = side ? x : 11 * w - y;
                geo.pts.push_back({a, b, w});
            }
        // 在 a,b 接近 22/5 时，按小角列跨过零的位置再切分。
        if (!G.half && grid >= 64 && m == 4 && abs(x.m - 9 * K) < K && abs(y.m - 9 * K) < K) {
            for (auto [c, d] : G.xy) {
                if ((c - d) % 6 == 0 || max({abs(c), abs(d), abs(c + d)}) > 8)
                    continue;
                Ang v = geo.value(c, d);
                I k = down(v.lo(), 22 * K) + 1;
                if (v.hi() <= 22 * K * k)
                    continue;
                Screen::P line =
                    side ? Screen::P{-d, -c, 11 * (c - k)} : Screen::P{c, d, -11 * (k + d)};
                for (auto f : {line, Screen::neg(line)}) {
                    Layer L;
                    for (auto &r : input) {
                        auto part = Screen::clip(r.v, f);
                        if (Screen::valid(part, G.half))
                            L.push_back({std::move(part), r.lo, r.hi});
                    }
                    go(i, j, grid, L, bands, level);
                }
                return;
            }
        }
        auto [d, e] = G.half ? pair<int, int>{} : geo.relation();
        vector<Local> alt;
        if (d || e) {
            alt.emplace_back(G.R, false, d, e);
            alt.back().budget = G.budget;
        }
        Local &group = alt.empty() ? G : alt.back();
        Bands next;
        for (I v : bands)
            for (int k : {-1, 1}) {
                Ang u{v + k * K / grid, K / grid};
                // 第六节已整块排除，无须对位移重复枚举。
                if (m == 3 && low >= U / 2 && x.hi() <= 11 * K && y.hi() <= 11 * K &&
                    min(x.lo(), y.lo()) >= 11 * K - K / 32 && abs(u.m - 14 * K) + u.r <= K / 32) {
                    shift++;
                    continue;
                }
                I low2 = low;
                if (grid >= 256 && low2 < U / 4 && integerTest(x, y, u)) {
                    if (high <= U / 4)
                        continue;
                    low2 = U / 4;
                }
                MX P(group, m, x, y, u, low2, high);
                P.limit = LPcap;
                P.geo = &geo;
                total[level]++;
                bool live = P.full();
                calls[level] += P.calls;
                if (!live)
                    continue;
                if (P.calls > P.limit)
                    cap[level]++;
                keeps[level]++;
                next.push_back(u.m);
            }
        if (next.empty())
            return;
        if (level == levels) {
            remain++;
            if (remain <= limit) {
                printf("left %.8f %.8f %.8f %.8f %.6f %.6f", double(x.lo()) / (2 * K),
                       double(x.hi()) / (2 * K), double(y.lo()) / (2 * K), double(y.hi()) / (2 * K),
                       double(low) / U, double(high) / U);
                for (I t : next)
                    printf(" %.7f", double(t) / (2 * K));
                puts("");
                fflush(stdout);
            }
            return;
        }
        for (int p : {0, 1})
            for (int q : {0, 1}) {
                Layer L;
                I h = 2 * grid, A = 2 * i + 1, B = 2 * j + 1;
                for (const auto &r : input) {
                    auto part = Screen::clip(
                        Screen::clip(r.v, p ? Screen::P{h, 0, -A} : Screen::P{-h, 0, A}),
                        q ? Screen::P{0, -h, 11 * h - B} : Screen::P{0, h, B - 11 * h});
                    if (Screen::valid(part, G.half))
                        L.push_back({std::move(part), r.lo, r.hi});
                }
                go(2 * i + p, 2 * j + q, h, L, next, level + 1);
            }
    }
    void run() {
        Bands bands;
        int g = 16;
        for (int i = 0; i < 11 * g / 2; i++)
            bands.push_back((4 * i + 2) * K / g);
        Screen::Scan scanner(m, 7, G.half, g, 16);
        scanner.run();
        for (auto &[p, z] : scanner.store) {
            auto [i, j] = p;
            go(i, j, g, z, bands, 0);
        }
        auto sum = [](const I(&v)[8]) { return accumulate(begin(v), end(v), I(0)); };
        std::cout << "mode=" << m << " half=" << G.half << " side=" << side
                  << " screen=" << scanner.allnodes << " pieces=" << scanner.allpieces
                  << " boxes=" << sum(boxes) << " bands=" << sum(total) << " lp=" << sum(calls)
                  << " split=" << sum(keeps) << " cap=" << sum(cap) << " normalized=" << dual
                  << " retry_plain=" << partial << " shift=" << shift << " unresolved=" << remain
                  << std::endl;
        must(remain == 0);
    }
};
int main() {
    Local shifted(3, false);
    I count = 0, work = 0;
    for (int z = 0; z < 3; z++)
        for (int side : {0, 1})
            for (int ban : {0, 3})
                for (int s : {-1, 1}) {
                    Dual::Shift T(shifted, 64, side, ban, s, U / 2 + z * U / 18,
                                  U / 2 + (z + 1) * U / 18 + 1);
                    must(!T.run());
                    count++;
                    work += T.calls;
                }
    std::cout << "shift_systems=" << count << " shift_lp=" << work << std::endl;
    for (int m : {3, -3, 4})
        for (bool half : {false, true})
            for (int side : {0, 1}) {
                Tree tree(m, half, side);
                tree.run();
            }
    std::cout << "all twelve modes certified" << std::endl;
}
