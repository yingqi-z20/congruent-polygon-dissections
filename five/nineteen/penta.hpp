#pragma once
#include "project.hpp"
#include <iostream>
#include <unordered_map>
namespace Tangent {
constexpr I K = 1 << 18, W0 = 1 << 16;
constexpr int D = 5;
using Forms = array<I, 6>;
using Point5 = array<Z, 6>;
using Coords = array<I, 5>;
using On = array<int, 5>;
constexpr int C = 0, Y = 1, A = 2, B = 3, T = 4, X = 5;
inline Forms neg(Forms f) {
    for (I &i : f)
        i = -i;
    return f;
}
inline I divceil(I a, I b) { return -divfloor(-a, b); }
inline void bound(Forms f) {
    ck(abs(f[C]) <= 4 * K && abs(f[Y]) <= 4 * K && abs(f[X]) <= 8 * K && abs(f[A]) <= 80 && abs(f[B]) <= 80 &&
       abs(f[T]) <= 80);
}
inline I eval(const Forms &f, const Coords &z) {
    return f[0] * z[0] + f[1] * z[1] + f[2] * z[2] + f[3] * z[3] + f[4] * z[4] + W0 * f[X];
}
// Cofactors of a five-row matrix, evaluated over subsets of its columns.
struct Vertex {
    Point5 q;
    Coords a;
    On on;
    Z evalz(const Forms &f) const {
        Z v = 0;
        for (int i = 0; i <= D; i++)
            v += f[i] * q[i];
        return v;
    }
    Vertex(const vector<Forms> &p, On u) : on(u) {
        Z d[64]{};
        d[0] = 1;
        for (int s = 1; s < 63; s++) {
            const Forms &f = p[u[__builtin_popcount((unsigned)s) - 1]];
            Z w = 0;
            int i = 1;
            for (int t = s; t; t &= t - 1) {
                int v = __builtin_ctz(t);
                w += i * f[v] * d[s ^ (1 << v)];
                i = -i;
            }
            d[s] = w;
        }
        for (int i = 0; i < 6; i++)
            q[i] = (i % 2 ? -1 : 1) * d[63 ^ (1 << i)];
        if (q[5] < 0)
            for (auto &z : q)
                z = -z;
        ck(q[5] > 0);
        for (int i = 0; i < 5; i++) {
            ck(mag(q[i]) <= Z(i < 2 ? 1 : 4 * K) * q[5]);
            a[i] = I((W0 * q[i]) / q[5]);
            ck(!evalz(p[u[i]]));
        }
    }
};
struct Body {
    vector<Forms> p;
    vector<Vertex> v;
    Body() {
        for (int i = 0; i < D; i++)
            for (int s : {-1, 1}) {
                Forms f{};
                f[i] = s * (i < 2 ? K : 1);
                f[X] = i == 0 ? (s < 0 ? 0 : -K) : i == 1 ? -K : -4 * K;
                p.push_back(f);
            }
        for (int i = 0; i < 32; i++) {
            On u;
            for (int j = 0; j < 5; j++)
                u[j] = 2 * j + ((i >> j) & 1);
            v.emplace_back(p, u);
        }
    }
    bool clip(Forms f) {
        bound(f);
        vector<int> yes, no;
        for (int k = 0;; k++) {
            ck(k < 4096);
            yes.clear();
            no.clear();
            bool strict = true;
            for (int i = 0; i < int(v.size()); i++) {
                Z h = v[i].evalz(f);
                if (!h) {
                    strict = false;
                    break;
                }
                (h < 0 ? yes : no).push_back(i);
            }
            if (strict)
                break;
            --f[X];
        }
        if (no.empty())
            return true;
        if (yes.empty())
            return false;
        bound(f);
        int idx = p.size();
        p.push_back(f);
        vector<Vertex> next;
        next.reserve(yes.size() * 2);
        for (int j : yes)
            next.push_back(v[j]);
        for (int i : no)
            for (int j : yes) {
                On u;
                int k = 0;
                for (int a : v[i].on)
                    for (int b : v[j].on)
                        if (a == b)
                            u[k++] = a;
                ck(k < 5);
                if (k == 4) {
                    u[4] = idx;
                    next.emplace_back(p, u);
                }
            }
        ck(next.size() >= yes.size() + 5);
        v.swap(next);
        return true;
    }
    Coords center() const {
        ck(v.size() < 1000000);
        Coords a{};
        for (auto &u : v)
            for (int j = 0; j < D; j++)
                a[j] += u.a[j];
        for (I &x : a)
            x /= I(v.size());
        return a;
    }
    bool possible(const Forms &f) const {
        for (auto &q : v)
            if (q.evalz(f) <= 0)
                return true;
        return false;
    }
};
} // namespace Tangent
