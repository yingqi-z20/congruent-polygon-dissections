#pragma once
// Independent cross-check of gap.py. Reuse the finite-window branching
// of the 17-gon calculation, with unmerged lattice sites.
#include "../../seventeen/logic.hpp"
static_assert(!DIRECT);
#include <iostream>
#include <numeric>
struct V {
    I x = 0, y = 0, z = 0;
    bool zero() const { return !x && !y && !z; }
    V operator+(const V &u) const { return {x + u.x, y + u.y, z + u.z}; }
    V operator-(const V &u) const { return {x - u.x, y - u.y, z - u.z}; }
    V cross(V v) const { return {y * v.z - z * v.y, z * v.x - x * v.z, x * v.y - y * v.x}; }
    I dot(V v) const { return x * v.x + y * v.y + z * v.z; }
};
struct Lin {
    V v, w;
    int rank = 0;
    void add(V u) {
        if (u.zero() || rank >= 3)
            return;
        if (!rank)
            v = u, rank = 1;
        else if (rank == 1) {
            if ((w = v.cross(u)).zero())
                return;
            rank = 2;
        } else if (w.dot(u))
            rank = 3;
    }
    bool good(I a, I b, I da, I db, I D) const {
        if (rank < 2)
            return true;
        if (rank > 2)
            return false;
        if (!w.z)
            return true;
        I k = gcd(gcd(abs(w.x), abs(w.y)), abs(w.z));
        I A = w.x / k, B = -w.y / k, H = w.z / k;
        if (H < 0)
            A = -A, B = -B, H = -H;
        // Only a normal proportional to (a,-b,h) can carry rank two.
        if (A <= 0 || B <= A || A + B >= H || gcd(A, I(6)) != 1 || (A - B) % 6 || H % 6 ||
            3 * (A + B) % H == 0)
            return true;
        if (w.z < 0) {
            auto z = w;
            z.x = -z.x;
            z.y = -z.y;
            z.z = -z.z;
            return z.x * D < a * z.z || z.x * D > (a + da) * z.z || -z.y * D < b * z.z ||
                   -z.y * D > (b + db) * z.z;
        }
        return w.x * D < a * w.z || w.x * D > (a + da) * w.z || -w.y * D < b * w.z ||
               -w.y * D > (b + db) * w.z;
    }
};
int low(I a, I D) { return a / D - (a % D < 0); }
struct Solver {
    int N, R, B, T;
    Logic l;
    Lin last;
    struct Shift {
        int a, b;
    };
    vector<Shift> pos;
    vector<int> ban[3], pref[3];
    I calls = 0, tasks = 0, steps = 0, over = 0;
    int rank = 0;
    Solver(int n, int r, int budget, int iter) : N(n), R(r), B(budget), T(iter), l(r) {
        l.maxsteps = B;
        for (int d : {0, 1, 2})
            ban[d].resize(N), pref[d].resize(2 * N + 1);
    }
    void prefix() {
        for (int k : {0, 1, 2}) {
            int n = 0;
            for (int j = 0; j < N * 2; ++j) {
                n += !ban[k][j % N];
                pref[k][j + 1] = n;
            }
        }
    }
    bool any(int k, int s, Shift v) const {
        int a = (s + v.a + N * (R + 5)) % N, b = a + min(v.b - v.a, N - 1);
        return pref[k][b + 1] > pref[k][a];
    }
    bool run(I a, I b, I da, I db, I D) {
        ++tasks;
        // Position of (i,j) relative to its starting cell.
        auto d = [&](int i, int j) {
            return Shift{low(N * (a * i - b * j + min(i, 0) * da - max(j, 0) * db), D),
                         -low(-N * (a * i - b * j + max(i, 0) * da - min(j, 0) * db), D)};
        };
        pos.clear();
        for (auto [i, j] : l.xy)
            pos.push_back(d(i, j));
        for (int u : {0, 1, 2})
            for (int k = 0; k < N; k++)
                ban[u][k] = (4 * k >= 3 * N);
        Lin g;
        for (int it = 0; it <= T; it++) {
            prefix();
            int changed = 0;
            for (int u : {0, 1})
                for (int k = 0; k < N; k++)
                    if (!ban[u][k]) {
                        bool ok = true;
                        for (int z : l.cols[u])
                            ok &= any(2, k, pos[z / 2]);
                        if (ok && it) {
                            calls++;
                            ok = l.run(
                                [&](int i) {
                                    if (!any(i % 2, k, pos[i / 2]))
                                        return false;
                                    for (int z : l.cols[i])
                                        if (!any(2, k, pos[z / 2]))
                                            return false;
                                    return true;
                                },
                                u);
                            steps += l.visits;
                            if (l.visits > B)
                                ++over;
                        }
                        if (!ok)
                            ban[u][k] = 1, changed++;
                    }
            prefix();

            for (int k = 0; k < N; k++)
                if (!ban[2][k]) {
                    bool ok = true;
                    for (int row : {0, 1}) {
                        bool fine = false;
                        for (int col : l.rows[row])
                            fine |= any(col % 2, k, pos[col / 2]);
                        ok &= fine;
                    }
                    if (!ok)
                        ban[2][k] = ban[0][k] = ban[1][k] = 1, changed++;
                }
            // Collect the sums on fundamental cycles of the graph.
            g = Lin();
            vector<V> origin(N);
            vector<int> queue;
            vector<char> seen(N);
            for (int k = 0; k < N && g.rank < 3; k++)
                if (!seen[k] && !ban[2][k]) {
                    queue.clear();
                    queue.push_back(k);
                    seen[k] = 1;
                    for (size_t j = 0; j < queue.size() && g.rank < 3; j++) {
                        int x = queue[j];
                        for (int step : {0, 1})
                            for (int sign : {1, -1}) {
                                int m = step ? 0 : sign, n = step ? sign : 0;
                                auto s = d(m, n);
                                for (int y = x + s.a; y <= x + s.b; y++) {
                                    int t = low(y, N), z = y - t * N;
                                    if (ban[2][z] || (ban[sign < 0][x] && ban[sign > 0][z]))
                                        continue;
                                    V p = origin[x] + V{m, n, -t};
                                    if (seen[z])
                                        g.add(p - origin[z]);
                                    else {
                                        origin[z] = p;
                                        seen[z] = 1;
                                        queue.push_back(z);
                                    }
                                }
                            }
                    }
                }
            last = g;
            rank = g.rank;
            if (g.good(a, b, da, db, D))
                return true;
            if (!changed && it)
                break;
        }
        return false;
    }
};
using Box = pair<int, int>;
bool keep(int a, int b, int n) {
    if (a >= b + 1 || a + b >= n)
        return false;
    int t = n - a - b;
    vector<int> lo{a, b, t - 2}, hi{a + 1, b + 1, t};
    sort(lo.begin(), lo.end());
    sort(hi.begin(), hi.end());
    return hi[1] * 4 > n && lo[1] * 8 < 3 * n && 4 * (hi[2] - lo[0]) > n;
}

