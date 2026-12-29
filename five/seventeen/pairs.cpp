#include "project.hpp"
#include <iostream>
// x = |a-A| / (|a-A| + |b-B|), t below is the normalised direction error.
// Track affine lower/upper bounds on t. Each new bound is compared with
// all opposite bounds. On projection to x the feasible set is an interval.
struct Range {
    int lo = 0, ld = 1, hi = 1, hd = 1;
    bool left = true, right = true;
    vector<Ray> lower, upper;
    vector<pair<int, Ray>> ends;
    bool bound(I p, I q, bool strict) {
        // p*x+q >= 0
        if (p == 0)
            return strict ? q > 0 : q >= 0;
        if (p > 0) {
            if (-q * ld > p * lo) {
                lo = -q;
                ld = p;
                left = strict;
            } else if (-q * ld == p * lo)
                left |= strict;
        } else {
            if (-q * hd > p * hi) {
                hi = q;
                hd = -p;
                right = strict;
            } else if (-q * hd == p * hi)
                right |= strict;
        }
        if (lo * hd < hi * ld)
            return true;
        return lo * hd == hi * ld && !left && !right;
    }
    bool add(Ray z) {
        // x*z.x + t*z.y + z.h >0
        if (!z.y)
            return bound(z.x, z.h, true);
        auto &w = z.y > 0 ? upper : lower;
        I sign = z.y > 0 ? 1 : -1;
        for (auto r : w)
            if (!bound(sign * (r.x * z.y - z.x * r.y), sign * (r.h * z.y - z.h * r.y), true))
                return false;
        (z.y > 0 ? lower : upper).push_back(z);
        return true;
    }
    bool put(int side, Ray d, int K) {
        // d is positive error at this endpoint
        if (!add(d))
            return false;
        auto diff = [&](Ray p, Ray q) { return Ray{K * p.x - q.x, K * p.y - q.y, K * p.h - q.h}; };
        for (auto [s, r] : ends)
            if (side == s && (!add(diff(d, r)) || !add(diff(r, d))))
                return false;
        ends.emplace_back(side, d);
        return true;
    }
};
struct PairSearch : Logic {
    int A, B, T, sa, sb;
    static constexpr int K = 2;
    PairSearch(int R, int a, int b, int t, Fold f = {}) : Logic(R, f), A(a), B(b), T(t) { maxsteps = 500000; }
    bool ok(int u, Range &box) {
        auto [i, k] = xy[u / 2];
        int e = (u % 2 ? -1 : 1);
        int w = mod(e * (2 * i * A - 2 * k * B) - T + 17, 34) - 17;
        if (abs(w) < 7)
            return false;
        for (int z : cols[u]) {
            auto [x, y] = xy[z / 2];
            int l = mod(x * A - y * B + 8, 17) - 8;
            int p = x * sa + y * sb, q = -y * sb;
            if (!l && ((x - y) % 6 || !box.bound(p, q, false) || !box.bound(-p, -q, false)))
                return false;

            if (abs(l) == 1) {
                if (!box.bound(l * p, l * q, false))
                    return false;
            }
        }
        if (abs(w) == 7) {
            int sign = w > 0 ? 1 : -1;
            if (!box.put(sign, {sign * e * (i * sa + k * sb), -sign, -sign * e * k * sb}, K))
                return false;
        }
        return true;
    }
    bool dfs(int d, const Range &box) {
        if (++visits > maxsteps)
            return true;
        int best = 4, x = -1;
        for (int j = size - 1; j >= 0; j--) {
            int i = need[j];
            if (st[i] != 1)
                continue;
            if (deg[i] < best) {
                best = deg[i];
                x = i;
                if (best == 1)
                    break;
            }
        }
        if (x < 0)
            return true;
        auto p = log.size();
        for (int u : rows[x])
            if (!off[u]) {
                Range q = box;

                if (ok(u, q) && occupy(u) && dfs(d + 1, q))
                    return true;
                back(p);
            }
        return false;
    }
    bool test(int a, int b) {
        sa = a;
        sb = b;
        Range init;
        if (A == 3 && B == 4) {
            init.lo = init.hi = 1;
            init.ld = init.hd = 8;
            init.left = init.right = false;
        }
        fill(off.begin(), off.end(), 0);
        fill(deg.begin(), deg.end(), 3);
        fill(st.begin(), st.end(), 0);
        visits = 0;
        sol.clear();
        log.clear();
        st[0] = st[1] = 1;
        need[0] = 0;
        need[1] = 1;
        size = 2;
        for (int i = 0; i < cn; i++) {
            Range b = init;
            if (!ok(i, b) && !forbid(i))
                return false;
        }
        return dfs(0, init);
    }
};
int main() {
    cout << "J A B 2t radius sign_a sign_b calls open" << endl;
    for (int b : {4, 5}) {
        int t = b == 4 ? 29 : 31;
        PairSearch p(18, 3, b, t, b == 4 ? Local::Fold{7, 1, 0} : Local::Fold{});
        for (int sa : {-1, 1})
            for (int sb : {-1, 1}) {
                if (b == 4 && (sa < 0 || sb < 0))
                    continue;
                bool pass = p.test(sa, sb);
                cout << 0 << " " << 3 << " " << b << " " << t << " " << 18 << " " << sa << " " << sb << " "
                     << p.visits << " " << pass << endl;
                ck(!pass);
            }
    }
}
