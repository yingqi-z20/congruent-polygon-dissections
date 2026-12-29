#pragma once
#include "angles.hpp"
struct Gap : Logic {
    vector<Arc> range;
    vector<Ray> cuts;
    vector<int> dis;
    Gap(int r, Fold f) : Logic(r, f), range(n / 2), cuts(n / 2), dis(n / 2) {}
    void set(const Region &A) {
        int i = 0;
        for (auto [a, b] : xy)
            range[i++] = A.bounds(a, -b);
    }
    // 返回 true 表示尚可能。允许的角带为 {0}∪[f,19-b] 及其周期平移。
    bool permit(int i, I f, I b, Ray &cut) const {
        cut = {};
        auto [l, r] = range[i];
        if (l == r) {
            l = mod(l, N);
            return !l || (l >= f && l <= N - b);
        }
        auto [x, y] = xy[i];
        I k = divfloor((l + r) / 2 + b, N) * N;
        // 若有一个周期边界过内部，先取靠近中心的一条。
        for (I w : {k, k + f, k - b, k + N - b, k - N + f, k - N, k + N}) {
            if (l < w && w < r) {
                cut = {F * x, -F * y, -w};
                return true;
            }
        }
        return !(l >= k - b && r <= k + f);
    }
    void mark(I f, I b) {
        for (int i = 0; i < n / 2; i++)
            dis[i] = !permit(i, f, b, cuts[i]);
    }
    bool allow(int u) const {
        for (int i : cols[u])
            if (dis[i / 2])
                return false;
        return true;
    }
    bool trial(I f, I b) {
        mark(f, b);
        return run([&](int u) { return allow(u); });
    }
    int suggestion() const {
        int i = n;
        if (sol.empty()) {
            for (int j = 0; j < n / 2; j++)
                if (cuts[j])
                    return j;
        } else
            for (int u : sol)
                for (int j : cols[u])
                    if (cuts[j / 2])
                        i = min(i, j / 2);
        return i == n ? -1 : i;
    }
};
struct Bank {
    using Key = array<int, 4>;
    map<Key, unique_ptr<Gap>> db;
    unique_ptr<Gap> pt;
    Key last{};
    Gap &get(const Region &V, int R) {
        auto f = V.fold(R);
        Key k{R, f.a, f.b, f.h};
        if (f.h) {
            if (!pt || last != k) {
                last = k;
                pt = make_unique<Gap>(R, f);
            }
            return *pt;
        }
        auto &p = db[k];
        if (!p)
            p = make_unique<Gap>(R, f);
        return *p;
    }
};
