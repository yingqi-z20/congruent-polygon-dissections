#pragma once
#include "base.hpp"
// 第 2u 和 2u+1 行是一对占用行，对应的两列分别是 P 和 M。
// 只构造能触及半径 R 内行的列，半径 R+2 的行也记录重复占用。
struct Local {
    using Coord = pair<int, int>;
    vector<Coord> xy;
    map<Coord, int> where;
    vector<array<int, 3>> rows, col;
    int n, mid, R, budget = 3000;
    vector<int> occ, pending, chosen, en;
    bool half;
    int D = 0, E = 0;
    int weight(int i, int j) { return half ? abs(i - j) : max({abs(i), abs(j), abs(i + j)}); }
    // 可对已知角度关系 (D,E) 取商。half 是 (2,2) 的特例，使用条带形区域。
    Coord id(int i, int j) {
        if (D) {
            int q = int(down(i, abs(D))) * (D > 0 ? 1 : -1);
            return {i - q * D, j - q * E};
        }
        if (E)
            return {i, (j % abs(E) + abs(E)) % abs(E)};
        return half ? Coord(i - j, (j % 2 + 2) % 2) : Coord(i, j);
    }
    Local(int r, bool h, int d = 0, int e = 0) : R(r), half(h), D(d), E(e) {
        auto put = [&](int i, int j) {
            auto t = id(i, j);
            if (where.count(t))
                return;
            where[t] = int(xy.size());
            xy.push_back({i, j});
        };
        for (int w = 0; w <= R + 2; w++) {
            if (half) {
                for (int v : {-w, w})
                    for (int j : {0, 1})
                        put(v + j, j);
            } else
                for (int i = -w; i <= w; i++)
                    for (int j = -w; j <= w; j++)
                        if (weight(i, j) == w)
                            put(i, j);
            if (w == R)
                mid = 2 * int(xy.size());
        }
        n = int(xy.size());
        rows.assign(mid, {-1, -1, -1});
        for (int u = 0; u < n; u++) {
            auto [i, j] = xy[u];
            if (weight(i, j) > R + 1)
                continue;
            for (int s : {0, 1}) {
                int d = 1 - 2 * s;
                array<int, 3> c = {2 * where.at(id(i + d, j)) + s, 2 * where.at(id(i, j + d)) + s,
                                   2 * u + 1 - s};
                for (int k = 0; k < 3; k++)
                    if (c[k] < mid) {
                        must(rows[c[k]][k] == -1);
                        rows[c[k]][k] = 2 * u + s;
                    }
                must(int(col.size()) == 2 * u + s);
                col.push_back(c);
            }
        }
        for (auto a : rows)
            for (int t : a)
                must(t >= 0);
        occ.resize(2 * n);
        pending.resize(4 * n);
        chosen.resize(2 * n);
        en.resize(col.size());
    }
    int visited = 0, deep = 0;
    template <class F> bool search(int p, int d, F &enabled) {
        // 超出预算解释为未知，绝不用于证明矛盾。
        if (++visited > budget) {
            deep = -1;
            return true;
        }
        int best = 4, rec[3] = {};
        for (int t = 0; t < p; t++)
            if (!occ[pending[t]]) {
                int k = 0, valid[3];
                for (int q : rows[pending[t]]) {
                    auto C = col[q];
                    if (occ[C[0]] || occ[C[1]] || occ[C[2]])
                        continue;
                    if (en[q] == -1)
                        en[q] = enabled(q);
                    if (en[q])
                        valid[k++] = q;
                }
                if (!k)
                    return false;
                if (k < best) {
                    best = k;
                    copy_n(valid, k, rec);
                    if (k == 1)
                        break;
                }
            }
        if (best == 4) {
            deep = d;
            return true;
        }
        for (int j = 0; j < best; j++) {
            int q = rec[j], a = p;
            chosen[d] = q;
            for (int r : col[q]) {
                occ[r] = 1;
                if (r < mid && !occ[r ^ 1])
                    pending[a++] = r ^ 1;
            }
            bool ok = search(a, d + 1, enabled);
            for (int r : col[q])
                occ[r] = 0;
            if (ok)
                return true;
        }
        return false;
    }
    // Y 从两行都要占用开始。X 固定 P[0]=1，这一列的约束已单独检查。
    template <class F> bool test(bool X, F enabled) {
        visited = 0;
        deep = 0;
        fill(en.begin(), en.end(), -1);
        if (!X) {
            pending[0] = 0;
            pending[1] = 1;
            return search(2, 0, enabled);
        }
        int p = 0;
        for (int r : col[0]) {
            occ[r] = 1;
            if (r < mid)
                pending[p++] = r ^ 1;
        }
        bool ok = search(p, 0, enabled);
        for (int r : col[0])
            occ[r] = 0;
        return ok;
    }
};
