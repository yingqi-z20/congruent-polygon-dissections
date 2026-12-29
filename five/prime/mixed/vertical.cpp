// Alternative verification of vertical.py. No rounding and no folded sites.
#include "graph.hpp"
#include <set>

struct Fraction {
    I p, q;
    bool operator<(Fraction b) const { return p * b.q < b.p * q; }
};

struct Left {
    Logic w;
    I calls = 0, visited = 0, cutoffs = 0, ranges = 0;
    int radius;
    Left(int r) : w(r), radius(r) { w.maxsteps = 2000; }
    // alpha=p/q, rho=m/d, d | q. All positions are in units of 1/(4*q).
    bool angle(I p, I q, I m, I d) {
        ck(q > 0 && q % d == 0);
        auto mod = [&](I t) { return (t % (4 * q) + 4 * q) % (4 * q); };
        vector<I> pos;
        set<I> edges{0};
        for (auto [i, j] : w.xy) {
            if (i < j) {
                pos.push_back(-1);
                continue;
            }
            I v = mod(4 * ((i - j) * p - j * m * (q / d)));
            pos.push_back(v);
            edges.insert(mod(-v));
            edges.insert(mod(3 * q - v));
        }
        for (I y : edges) {
            if (y >= 3 * q)
                break;
            bool ok = w.gap([&](int z) { return pos[z] >= 0 && mod(y + pos[z]) < 3 * q; });
            calls++;
            visited += w.visits;
            cutoffs += w.visits > w.maxsteps;
            if (ok)
                return false;
        }
        return true;
    }
    // If the space forces a unique vertical ratio, check every possible
    // angular pattern about a site of minimal i-j.
    bool closes(Lin s, int a, int b, int n) {
        if (!s.rank)
            return true;
        if (s.rank > 2)
            return false;
        I m, d;
        if (s.rank == 1) {
            if (!s.v.x || s.v.x != s.v.y)
                return true;
            m = s.v.z;
            d = s.v.x;
        } else {
            m = -s.w.x - s.w.y;
            d = s.w.z;
            if (!d)
                return m != 0;
        }
        if (d < 0)
            m = -m, d = -d;
        if (m <= 0 || m >= d)
            return true;
        I g = gcd(m, d);
        m /= g;
        d /= g;
        if (d <= 3)
            return true;
        I A = max(a * d, b * d - n * m), B = min((a + 1) * d, (b + 1) * d - n * m);
        if (A > B)
            return true;
        ranges++;
        if (A == B)
            return angle(A, n * d, m, d);
        set<Fraction> cuts{{A, n * d}, {B, n * d}};
        for (I k = 1; k <= 2 * radius + 4; k++)
            for (I j = A * 4 * k / n + 1; j * n < B * 4 * k; j++)
                cuts.insert({j, 4 * k * d});
        // Use mediants rather than arithmetic means.
        for (auto it = cuts.begin(); next(it) != cuts.end(); it++) {
            auto [p, q] = *it;
            auto [u, v] = *next(it);
            if (!angle(p + u, q + v, m, d))
                return false;
        }
        return true;
    }
};

void test(int base, int factor, int radius, int budget, int window) {
    vector<Box> input;
    for (int a = 0; 2 * a < base; a++)
        for (int b = a; b < base - a; b++)
            input.emplace_back(a, b);
    for (int n = base; n <= 512; n *= 2) {
        Left l(window);
        Solver g(factor * n, radius, budget, 6);
        vector<Box> todo;
        for (auto [a, b] : input) {
            if (!keep(a, b, n))
                continue;
            if (16 * a >= 3 * n && 16 * (b + 1) <= 5 * n)
                continue;
            if (64 * (a + 1) <= n && ((64 * (b + 1) <= 17 * n && 64 * b >= 15 * n) ||
                                      (64 * (b + 1) <= 49 * n && 64 * b >= 47 * n)))
                continue;
            if (g.run(a, b, 1, 1, n) && l.closes(g.last, a, b, n))
                continue;
            for (int i : {0, 1})
                for (int j : {0, 1})
                    todo.emplace_back(a * 2 + i, b * 2 + j);
        }
        cout << "n " << n << " cells " << g.tasks << " ranges " << l.ranges << " queries "
             << l.calls << " visits " << l.visited << " cutoffs " << l.cutoffs << " open "
             << todo.size() / 4 << endl;
        input.swap(todo);
        if (input.empty())
            return;
    }
    ck(false);
}

int main() {
    test(64, 2, 2, 16, 3);
    test(128, 3, 3, 120, 4);
    test(192, 2, 4, 500, 3);
}
