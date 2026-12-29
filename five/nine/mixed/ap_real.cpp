// v is real and l is nonzero. See 四维核几何.md.
#include "../direct/balls.hpp"
#include <cstdio>
#include <ctime>
#include <stdexcept>
#include <vector>
using namespace std;
using namespace nine;
struct Label {
    int a[9];
    int cover;
};
struct Work : Polygon {
    int r, l, sg;
    vector<Label> W;
    vector<pair<D, int>> roots;
    D off[9], center[9], C;
    int permission[3][2][4];
    int perm[9], ncycles, period;
    int trans[4][16];
    Work(int a, int b, int s) : r(a), l(b), sg(s) {
        int lab[512];
        for (int i = 0; i < 512; i++) {
            int h = (i << r | i >> (9 - r)) & 511;
            int k = (i >> r | i << (9 - r)) & 511;
            lab[i] = (i & h || i & k || k & h) ? -1 : i | h | k;
        }
        for (int i = 0; i < 512; i++)
            if (lab[i] >= 0)
                for (int j = 0; j < 512; j++)
                    if (lab[j] == lab[i]) {
                        Label g;
                        g.cover = lab[i];
                        for (int h = 0; h < 9; h++)
                            g.a[h] = ((i >> h) & 1) | (((j >> h) & 1) << 1);
                        W.push_back(g);
                    }
        check(W.size() == 37);
        for (int h : {0, 4, 2, 6, 1, 7, 3, 5})
            for (int i : {4, 0, 3, 1, 2}) {
                if (!sg && (i || h > 4))
                    continue;
                D z = edge(i, h, 8);
                int forbidden = 0;
                for (int k = 1; k < 9; k++) {
                    D e = V[9 - k] - V[0];
                    for (int u : {i, h ? i : (i + 8) % 9})
                        if (sg * (e.x * N[u].x + e.y * N[u].y) > 100 * H)
                            forbidden |= 1 << k;
                }
                roots.push_back({z, forbidden});
            }
        ncycles = l % 3 == 0 ? 3 : 1;
        period = 9 / ncycles;
        for (int j = 0; j < 9; j++)
            perm[j] = (j / period + 2 * l * (j % period)) % 9;
        for (int P = 1; P <= 3; P++)
            for (int g = 0; g < 2; g++)
                for (int z = 0; z < 4; z++) {
                    int h = 0;
                    for (int t = 0; t <= 1; t++)
                        for (int u = 0; u <= 1; u++)
                            if ((z >> t & 1) && (g + t + u <= 1) && (P >> (g + t + u) & 1))
                                h |= 1 << u;
                    permission[P - 1][g][z] = h;
                }
        for (int a = 0; a < 4; a++)
            for (int m = 0; m < 16; m++) {
                int z = 0;
                for (int k = 0; k < 4; k++)
                    if ((m >> k & 1) && (a >> (k >> 1) & 1))
                        z |= 1 << (k & 1);
                trans[a][m] = z;
            }
    }
    // Index i links to i+2l.  A cycle closes when its final bit
    // agrees with its initial bit.  Try both initial bits.
    bool feasible(const int m[], const int P[], const Label &b) {
        for (int st = 0; st < 9; st += period) {
            bool ok = false;
            for (int e = 1; e <= 2; e++) {
                int z = e;
                for (int t = st; t < st + period && z; t++) {
                    int i = perm[t], j = (i + l) % 9;
                    z = trans[z][m[i]];
                    z = permission[P[j] - 1][(b.cover >> j) & 1][z];
                }
                if (z & e) {
                    ok = true;
                    break;
                }
            }
            if (!ok)
                return false;
        }
        return true;
    }
    // Return a 16-bit relation between the two source bits at each end.
    int solve(D z, int from, int d, int forbid = 0) {
        if (!sg && from >= 0) {
            int u = p(z);
            if (u == 1)
                return 1;
            if (!d)
                return 65535;
        }
        if (!d)
            return 65535;
        int P[9], T[9];
        int forbidden = 0;
        for (int j = 0; j < 9; j++) {
            P[j] = from < 0 && (!sg || !j) ? 2 : (forbid >> j & 1) ? 1 : p(z + center[j]);
            if (P[j] == 1)
                forbidden |= 1 << j;
        }
        if (forbidden == 511)
            return 1;
        for (int j = 0; j < 9; j++)
            if (j != from)
                T[j] = solve(off[j] - z, j, d - 1);
        int out = 0;
        for (const Label &b : W) {
            if (b.cover & forbidden)
                continue;
            int m[9];
            bool ok = true;
            for (int j = 0; j < 9; j++)
                if (j != from) {
                    m[j] = (T[j] >> (4 * b.a[j])) & 15;
                    if (!m[j]) {
                        ok = false;
                        break;
                    }
                }
            if (!ok)
                continue;
            if (from < 0) {
                if (feasible(m, P, b))
                    return 1;
            } else {
                for (int a = 0; a < 4; a++) {
                    int code = 1 << (4 * a + b.a[from]);
                    if (out & code)
                        continue;
                    m[from] = 1 << a;
                    if (feasible(m, P, b))
                        out |= code;
                }
            }
        }
        return out;
    }
    int dep = 3, limit = 10, maxd = 0;
    I hits[20] = {}, num = 0, miss = 0;
    int test(I c, I x, I w, int dh) {
        C = {c, 0, sg ? w : 0};
        for (int i = 0; i < 9; i++) {
            off[i] = D{x, 0, w}.rot(V[(9 - i) % 9]);
            center[i] = C.rot(V[(9 - i) % 9]);
        }
        for (int d = 2; d <= dep; d++) {
            if (d >= 3 && dh < 5)
                break;
            if (d >= 4 && dh < 7)
                break;
            if (d >= 5 && dh < 9)
                break;
            int n = dh <= 5 ? 5 : dh <= 8 ? 10 : 20;
            for (int i = 0; i < min(n, int(roots.size())); i++)
                if (!solve(roots[i].first - C, -1, d, roots[i].second))
                    return d;
        }
        return 0;
    }
    void visit(I c, I x, I w, int dh = 1) {
        ++num;
        maxd = max(maxd, dh);
        if (abs(x) - w > 2 * H + 2 * (abs(c) + w)) {
            hits[0]++;
            return;
        }
        int k = test(c, x, w, dh);
        if (k) {
            hits[k]++;
            return;
        }
        if (dh >= limit) {
            if (miss++ < 3)
                printf("miss r=%d l=%d c=%.6lf x=%.6lf w=%.6lf\n", r, l, double(c) / H,
                       double(x) / H, double(w) / H);
            return;
        }
        w /= 2;
        for (I h = sg ? -w : 0; h <= w; h += 2 * w)
            for (I i : {-w, w})
                visit(c + h, x + i, w, dh + 1);
    }
};
int main(int argc, char **argv) {
    check(argc == 1 || argc == 2);
    int count = 0;
    for (int a : {1, 2, 4})
        for (int l = 1; l <= 4; l++)
            for (int s : {0, 1, -1}) {
                if (argc > 1 && a != atoi(argv[1]))
                    continue;
                Work t(a, l, s);
                t.dep = 5;
                t.limit = 12;
                for (int i = s ? -5 : -1; i <= (s ? 5 : 1); i += 2)
                    t.visit(s * H, i * H, H);
                printf("%d %d %d nodes=%lld miss=%lld maxd=%d hits=", a, l, s, (long long)t.num,
                       (long long)t.miss, t.maxd);
                for (int j = 0; j <= t.dep; j++)
                    printf("%lld,", (long long)t.hits[j]);
                printf(" cpu=%.2f\n", double(clock()) / CLOCKS_PER_SEC);
                fflush(stdout);
                check(!t.miss);
                ++count;
            }
    check(count == (argc == 1 ? 36 : 12));
}
