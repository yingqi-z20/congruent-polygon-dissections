// Orbit compatibility for the second rotation about a real point.
#include "../direct/balls.hpp"
#include <cstdio>
#include <unordered_map>
#include <vector>
using namespace nine;
using namespace std;
unsigned short mat[32], comp[512][512], state[512], Wperm[32][32][32][3];
void setup() {
    // integer bit 0=Z; bit 1=Y with no selected; bit2=F;bit3=G;bit4=both. outside=bit1.
    for (int a = 0; a < 32; a++) {
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++) {
                int s = (i == 1 || j == 2) ? ((i == 1 && j == 0) || (i == 0 && j == 2) ? 0 : -1)
                                           : 1 + (j == 1) + 2 * (i == 2);
                if (s >= 0) {
                    if (a >> s & 1)
                        mat[a] |= 1 << (3 * i + j);
                    for (int m = 1; m < 512; m++)
                        if (m >> (3 * j + i) & 1)
                            state[m] |= 1 << s;
                }
            }
    }
    for (int a = 0; a < 512; a++)
        for (int b = 0; b < 512; b++)
            for (int i = 0; i < 3; i++)
                for (int k = 0; k < 3; k++)
                    if (a >> (3 * i + k) & 1)
                        comp[a][b] |= (b >> (3 * k) & 7) << (3 * i);
    for (int a = 0; a < 32; a++)
        for (int b = 0; b < 32; b++)
            for (int c = 0; c < 32; c++) {
                auto d = Wperm[a][b][c];
                if (a & b & c & 1)
                    d[0] = d[1] = d[2] = 1;
                for (int x = 0; x < 3; x++)
                    for (int y = 0; y < 3; y++) {
                        int j = 1 << (1 + (x == 0) + 2 * (y == 0)),
                            k = 1 << (1 + (x == 1) + 2 * (y == 1)),
                            l = 1 << (1 + (x == 2) + 2 * (y == 2));
                        if (a & j && b & k && c & l)
                            d[0] |= j, d[1] |= k, d[2] |= l;
                    }
            }
}

using Vec = array<int, 6>;
struct Hash {
    size_t operator()(const Vec &v) const {
        size_t k = 0xdecafe;
        for (int h : v)
            k = (k ^ h) * 0x100000001b3ULL;
        return k;
    }
};
template <int m> struct World {
    static constexpr int step = m / 3;
    I low, high;
    int l = 1;
    Polygon P;
    Vec offset[m];

    using Row = array<int, m>;

    struct Node {
        Vec u;
        Row nb, f;
        bool seen = false;
    };
    vector<Node> w, t;
    vector<int> Q;
    unordered_map<Vec, int, Hash> wid, tid;
    vector<array<int, 2>> p;

    // At the root use z tending to 1 from within P.  If one of the
    // two incident supporting conditions is tangent, those z still work.
    int status(const Vec &u, int sign) const {
        bool inside = true;
        int norm = 0;
        for (int i = 0; i < 6; i++)
            norm += abs(u[i]);
        check(norm <= 32);
        for (int j = 0; j < 9; j++) {
            I c = 0;
            for (int i = 0; i < 6; i++)
                c += sign * u[i] * P.V[(j + 9 - i) % 9].x;
            I err = 2 * norm;
            if (abs(c) <= err)
                c = err = 0;
            I a = sign * P.V[j].x - P.V[4].x, b = 4;
            bool near = sign == 1 && (j == 4 || j == 5);
            if (near)
                a = b = 0;
            I minval = (a - b) * H + min(low * c - abs(low) * err, high * c - abs(high) * err);
            I M = (a + b) * H + max(low * c + abs(low) * err, high * c + abs(high) * err);
            if (M < 0 || (near && M == 0 && c && (low == 0 || high == 0)))
                return 1;
            if (minval < 0 || (!near && minval == 0))
                inside = false;
        }
        return inside ? 2 : 3;
    }
    int insert(Vec u, bool isT) {
        auto &ix = isT ? tid : wid;
        auto &a = isT ? t : w;
        auto it = ix.find(u);
        if (it != ix.end())
            return it->second;
        int j = a.size();
        ix[u] = j;
        a.emplace_back();
        a.back().u = u;
        a.back().nb.fill(-1);
        if (!isT) {
            p.push_back({status(u, 1), m == 18 ? status(u, -1) : 1});
            for (int s = 0; s < m; s++)
                a.back().f[s] = p.back()[m == 18 ? s % 2 : 0] == 1 ? 2 : 31;
        }
        return j;
    }
    void push(int z) {
        if (z >= 0 && !t[z].seen)
            t[z].seen = true, Q.push_back(z);
    }
    bool put(int k, int s, int set) {
        Row &a = w[k].f;
        int b = a[s] & set;
        if (!b)
            return false;
        if (b == a[s])
            return true;
        a[s] = b;
        int pj = p[k][m == 18 ? s % 2 : 0];
        if (pj == 1)
            return true;
        int j = s % step;
        auto u0 = Wperm[a[j]][a[j + step]][a[j + 2 * step]];
        int u[3] = {u0[0], u0[1], u0[2]};
        if (pj == 3 && (a[j] & a[j + step] & a[j + 2 * step] & 2))
            for (auto &z : u)
                z |= 2;
        if (!u[0])
            return false;
        for (int e = 0; e < 3; e++) {
            int g = j + step * e;
            if (a[g] != u[e] || s == g)
                push(w[k].nb[g]);
            a[g] = u[e];
        }
        return true;
    }
    int angle(int i) { return i * l % m; }
    bool close(int k) {
        int pre[m + 1], suf = 273;
        pre[0] = 273;
        const Row &h = t[k].nb;
        for (int i = 0; i < m; i++) {
            int r = angle(i);
            pre[i + 1] = comp[pre[i]][mat[w[h[r]].f[r]]];
        }
        if (!(pre[m] & 273))
            return false;
        for (int i = m - 1; i >= 0; i--) {
            int s = angle(i);
            int possible = state[comp[suf][pre[i]]];
            suf = comp[mat[w[h[s]].f[s]]][suf];
            if (!put(h[s], s, possible))
                return false;
        }
        return true;
    }
    bool prop() {
        for (int i = 0; i < int(Q.size()); ++i) {
            int j = Q[i];
            t[j].seen = false;
            if (!close(j))
                return false;
        }
        Q.clear();
        return true;
    }
    World(I lo, I hi, int a) : low(lo), high(hi), l(a) {
        check(lo < hi && (lo >= 0 || hi <= 0) && lo >= -6 * H && hi <= 6 * H);
        for (int i = 0; i < m; i++) {
            int j = m == 18 ? 5 * i % 9 : i, sg = m == 18 && i % 2 ? -1 : 1;
            offset[i] = {};
            if (j < 6)
                offset[i][j] = sg;
            else
                offset[i][j - 6] = offset[i][j - 3] = -sg;
        }
        insert({}, false);
    }
    int go(int depth) {
        for (int d = 0, l0 = 0; d < depth; d++) {
            int hi = w.size();
            for (int k = l0; k < hi; k++) {
                for (int i = 0; i < m; i++)
                    if (w[k].nb[i] == -1 && p[k][m == 18 ? i % 2 : 0] != 1) {
                        Vec u = w[k].u;
                        for (int h = 0; h < 6; h++)
                            u[h] += offset[i][h];
                        int a = insert(u, true);
                        push(a);
                        for (int j = 0; j < m; j++) {
                            Vec q = u;
                            for (int h = 0; h < 6; h++)
                                q[h] -= offset[j][h];
                            int b = insert(q, false);
                            t[a].nb[j] = b;
                            w[b].nb[j] = a;
                        }
                    }
            }
            if (!prop())
                return d + 1;
            l0 = hi;
        }
        return 0;
    }
};
template <int m> struct Proof {
    int a, depth;
    int hits[10] = {}, miss = 0;
    void visit(I lo, I hi) {
        int h = 0;
        {
            World<m> test(lo, hi, a);
            h = test.go(depth);
        }
        if (h) {
            hits[h]++;
            return;
        }
        if (hi - lo <= H / 1024) {
            if (miss++ < 5)
                printf("failed a=%d [%ld,%ld]/H\n", a, long(lo), long(hi));
            return;
        }
        I mid = (lo + hi) / 2;
        visit(lo, mid);
        visit(mid, hi);
    }
    void run(I lo, I hi) {
        visit(lo, hi);
        printf("m=%d a=%d lo=%ld hi=%ld miss=%d counts=", m, a, long(lo), long(hi), miss);
        for (int i = 1; i <= depth; i++)
            printf("%s%d", i == 1 ? "" : ",", hits[i]);
        printf("\n");
        fflush(stdout);
        check(!miss);
    }
};
int main() {
    setup();
    for (int a : {1, 2, 4}) {
        Proof<9>{a, 3}.run(-4 * H, 0);
        if (a != 1)
            Proof<9>{a, 3}.run(0, 4 * H);
        else
            Proof<9>{a, 5}.run(2 * H / 7, 4 * H);
    }
    for (int a : {1, 5, 7}) {
        Proof<18>{a, (a == 1 ? 5 : 3)}.run(-6 * H, 0);
        Proof<18>{a, (a == 1 ? 5 : 3)}.run(0, 6 * H);
    }
}
