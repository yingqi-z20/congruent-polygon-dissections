// v is nonreal and r^l v is nonreal. See 四维核几何.md.
#include "../direct/balls.hpp"
#include <cstdio>
#include <ctime>
#include <stdexcept>
#include <vector>
using namespace std;
using namespace nine;
using Mask = uint64_t;
struct Work : Polygon {
    int r, l;
    Mask all = 0, q[18] = {}, gap[9] = {};
    Mask allow[3][9][16][16] = {}, root[3][18][16][4] = {};
    D off[18], center[9];
    int sign;
    bool turned;
    struct Point {
        D z;
        int j, h;
    };
    vector<Point> seeds;
    Point pt;
    int path[10] = {};
    I x, y, c, w;

    int angle(int j) const { return (j + 36) % 9; }
    int dep = 3, limit = 10, maxd = 0;
    I hits[20] = {}, num = 0, miss = 0;
    Work(int a, int b, int sg, bool alt) : r(a), l(b), sign(sg), turned(alt) {
        int idx = 0;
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
                        check(idx < 63);
                        Mask m = Mask(1) << idx++;
                        all |= m;
                        for (int k = 0; k < 9; k++) {
                            if ((i >> ((k + 9 - l) % 9)) & 1)
                                q[k] |= m;
                            if ((j >> ((k + l) % 9)) & 1)
                                q[k + 9] |= m;
                            if (!((lab[i] >> k) & 1))
                                gap[k] |= m;
                        }
                    }
        check(idx == 37);
        for (int k = 0; k < 9; k++)
            for (int u = 0; u < 4; u++)
                for (int v = 0; v < 4; v++) {
                    // The 2-bit code is 2*q_here + q_there.  Each of the two
                    // edges brings one such code to the current coverage equation.
                    int g = (u & 1) + (v & 1);
                    if (g > 1)
                        continue;
                    int revu = u / 2 + 2 * (u % 2), revv = v / 2 + 2 * (v % 2);
                    for (int j = 0; j < 3; j++) {
                        Mask m = ((u & 2) ? q[k] : ~q[k]) & ((v & 2) ? q[k + 9] : ~q[k + 9]) & all;
                        if (j == 0)
                            m &= g ? 0 : gap[k];
                        if (j == 1)
                            m &= g ? gap[k] : ~gap[k];
                        if (j == 2)
                            m &= g ? gap[k] : all;
                        for (int h = 0; h < 16; h++)
                            if ((h >> u) & 1) {
                                root[j][k + 9][h][revv] |= m;
                                for (int p = 0; p < 16; p++)
                                    if ((p >> v) & 1)
                                        allow[j][k][h][p] |= m;
                            }
                        for (int h = 0; h < 16; h++)
                            if ((h >> v) & 1)
                                root[j][k][h][revu] |= m;
                    }
                }
        for (int h : {0, 4, 2, 6, 1, 7, 3, 5}) {
            for (int i : {4, 0, 3, 1, 2}) {
                if (!sign && i)
                    continue;
                if (!sign && h > 4)
                    continue;
                seeds.push_back({edge(i, h, 8), i, h});
            }
        }
    }
    int poly(D z, int k, int L) {
        if (L == 0 && (!sign || !k))
            return 2;
        int t = p(z + center[k]);
        if (t != 3 || L > 6 || w > H / 64)
            return t;
        // L_j = H0 - Re(r^-j point) with H0=cos160deg
        int ep = (L % 2) ? -1 : 1;
        bool ok = true;
        for (int j = 0; j < 9; j++) {
            int b = angle(pt.j - j);
            I d = 8 * V[4].x - ep * ((8 - pt.h) * V[b].x + pt.h * V[angle(b + 1)].x);
            I e = 32;
            if (ep == 1 && (b == 4 || (b == 5 && !pt.h))) {
                d = 0;
                e = 0;
            }
            // j corresponds to outward normal -r^j. r^{j+4},r^{j+5} are adjacent vertices.
            I Ax = 0, Ay = 0, Ac = ep * V[angle(-j)].x - V[angle(-k - j)].x;
            for (int h = 0; h < L; h++) {
                int g = path[h], a = turned ? 0 : (g >= 9 ? l : -l);
                int r0 = angle(-g - a - j);
                int s = (L - 1 - h) % 2 ? -1 : 1;
                Ax -= s * V[r0].x;
                Ay += s * (g < 9 ? 1 : -1) * V[r0].y;
            }
            I lo = (d - e) * (H / 8), hi = (d + e) * (H / 8);
            bool lower = false, upper = false;
            auto interval = [&](I A, I val, bool excl) {
                if (abs(A) <= 12)
                    return; // exact zero
                I err = 12;
                I a = val - w, b = val + w;
                I u = A > 0 ? A * a : A * b, v = A > 0 ? A * b : A * a;
                lo += u - err * abs(A > 0 ? a : b);
                hi += v + err * abs(A > 0 ? b : a);
                if (excl && !u)
                    lower = true;
                if (excl && !v)
                    upper = true;
            };
            interval(Ax, x, false);
            interval(Ay, y, true);
            if (sign)
                interval(Ac, c, true);
            if (lo > 0 || (!lo && lower))
                return 1;
            if (hi > 0 || (!hi && !upper))
                ok = false;
        }
        return ok ? 2 : 3;
    }
    // A nonroot returns a 4-bit mask, in the parent's bit order.
    int solve(D z, int from, int d, int L = 0) {
        if (!sign) {
            if (poly(z, 0, L) == 1)
                return 1;
            if (!d)
                return 15;
        }
        if (!d) {
            int k = from % 9;
            int i = (k + (from >= 9 ? l : 9 - l)) % 9;
            int ans = poly(z, k, L) == 1 ? 3 : 15;
            if (poly(z, i, L) == 1 || poly(z, (i + r) % 9, L) == 1 ||
                poly(z, (i + 9 - r) % 9, L) == 1)
                ans &= 5;
            return ans;
        }
        Mask f = all;
        int P[9];
        int shared = !sign ? poly(z, 0, L) - 1 : 0;
        for (int k = 0; k < 9; k++) {
            P[k] = sign ? poly(z, k, L) - 1 : shared;
            if (!P[k])
                f &= gap[k];
        }
        for (int k = 0; k < 9; k++) {
            if (k == from || k + 9 == from)
                continue;
            if (!P[k] && !(f & (q[k] | q[k + 9])))
                continue;
            path[L] = k;
            int a = solve(off[k] - z, k, d - 1, L + 1);
            path[L] = k + 9;
            int b = solve(off[k + 9] - z, k + 9, d - 1, L + 1);
            f &= allow[P[k]][k][a][b];
            if (!f)
                return 0;
        }
        if (from < 0)
            return 1;
        path[L] = (from + 9) % 18;
        int t = solve(off[(from + 9) % 18] - z, (from + 9) % 18, d - 1, L + 1);
        int out = 0;
        for (int j = 0; j < 4; j++)
            if (root[P[from % 9]][from][t][j] & f)
                out |= 1 << j;
        return out;
    }
    void setup(D c, D a) {

        for (int k = 0; k < 9; k++) {
            center[k] = c.rot(V[(9 - k) % 9]);
            off[k] = a.rot(V[angle((turned ? 0 : l) - k)]);
            off[k + 9] = a.conj().rot(V[angle((turned ? 0 : -l) - k)]);
        }
    }
    int test(D c, D a, int dh) {
        if (!sign)
            check(c.x == 0 && c.w == 0);
        setup(c, a);
        for (int d = 1; d <= dep; d++) {
            if (d >= 2 && dh < 5)
                break;
            if (d >= 3 && dh < 7)
                break;
            if (d >= 4 && dh < 8)
                break;
            if (d >= 5 && dh < 9)
                break;
            if (d >= 6 && dh < 10)
                break;
            int n = dh <= 5 ? 5 : dh <= 7 ? 10 : 20;
            for (int i = 0; i < min(n, (int)seeds.size()); i++) {
                pt = seeds[i];
                if (!solve(pt.z - c, -1, d))
                    return d;
            }
        }
        return 0;
    }
    void visit(I c, I x, I y, I w, int dh = 0) {
        ++num;
        this->c = c;
        this->x = x;
        this->y = y;
        this->w = w;
        maxd = max(maxd, dh);
        D a = {x, y, (w * 3 + 1) / 2};
        if (abs(c) - w > 2 * H || a.norm() > sq(2 * H + 2 * (abs(c) + w) + a.w)) {
            hits[0]++;
            return;
        }
        if (!sign && r == 2 && l == 4) {
            D b = a.rot(V[turned ? 9 - l : l]);
            if (abs(y) - w > abs(b.y) + b.w) {
                hits[0]++;
                return;
            }
        }
        int k = test({c, 0, sign ? w : 0}, a, dh);
        if (k) {
            hits[k]++;
            return;
        }
        if (dh >= limit) {
            if (miss++ < 3)
                printf("miss r=%d l=%d c=%.6lf x=%.6lf y=%.6lf w=%.6lf\n", r, l, double(c) / H,
                       double(x) / H, double(y) / H, double(w) / H);
            return;
        }
        w /= 2;
        for (I h = sign ? -w : 0; h <= w; h += 2 * w)
            for (I i : {-w, w})
                for (I j : {-w, w})
                    visit(c + h, x + i, y + j, w, dh + 1);
    }
};
int main(int argc, char **argv) {
    check(argc == 1 || argc == 2);
    int count = 0;
    for (int r : {1, 2, 4})
        for (int l = 0; l < 5; l++)
            for (int s : {0, 1, -1}) {
                if (argc > 1 && atoi(argv[1]) != r)
                    continue;
                for (bool turned : {false, true}) {
                    if (turned && (s || r != 2 || l != 4))
                        continue;
                    Work t(r, l, s, turned);
                    t.dep = r == 4 && ((l == 1 && s == 1) || (l == 2 && s == 0)) ? 6
                            : r == 4 && l == 2 && s == -1                        ? 5
                                                                                 : 4;
                    t.limit = 12;
                    for (int i = s ? -5 : -1; i <= (s ? 5 : 1); i += 2)
                        for (int j = s ? -5 : -1; j <= (s ? 5 : 1); j += 2)
                            t.visit(s * H, i * H, j * H, H, 1);
                    printf("%d %d %d frame=%d nodes=%lld miss=%lld maxd=%d hits=", r, l, s,
                           int(turned), (long long)t.num, (long long)t.miss, t.maxd);
                    for (int j = 0; j <= t.dep; j++)
                        printf("%lld,", (long long)t.hits[j]);
                    printf(" cpu=%.2f\n", double(clock()) / CLOCKS_PER_SEC);
                    fflush(stdout);
                    check(!t.miss);
                    ++count;
                }
            }
    check(count == (argc == 1 ? 46 : 15 + (atoi(argv[1]) == 2)));
}
