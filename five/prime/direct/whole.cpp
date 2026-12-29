// The region B > h/2, h <= 100*A for p >= 23. All turn lengths are in units of 1/N.
#define DIRECT 1
#include "../../seventeen/gap.hpp"
#include <iostream>
using namespace std;
const I half = N / 2;
struct Both : Bank {
    static constexpr int steps = 8;
    int r = 8, budget = 2500, depth = 9, prec = 1024;
    I delta;
    vector<Region> again;
    static constexpr I p0 = 23, g0 = N / 4;
    I calls = 0, open = 0, cells = 0, stepsTaken = 0, orders = 0, branches = 0, limited = 0;
    I S, dg, ip, im;
    vector<char> ban[2];
    vector<int> sold[2];
    struct Hit {
        int u, v;
    };
    Ray cut;
    bool Pforbid(int sg, Arc a, I L) const {
        if (sg < 0)
            a = -a;
        I x = mod(a.l, N);
        if (!a.width())
            return x > 0 && x < L;
        return x + a.width() <= L;
    }
    bool Mforbid(int sg, Arc a, I L, Arc H) const {
        auto b = a - H;
        if (sg < 0)
            b = -b;
        I x = mod(b.l, N);
        return x + b.width() < L;
    }
    bool run(Gap &g, int j, I L, Arc H) {
        ++calls;
        bool t = g.run(
            [&](int u) {
                if (ban[j][u])
                    return false;
                return u % 2 ? !Mforbid(1 - 2 * j, g.range[u / 2], L, H)
                             : !Pforbid(1 - 2 * j, g.range[u / 2], L);
            },
            0);
        if (t)
            sold[j] = g.sol;
        return t;
    }
    // An M label near H must be strictly below H on the minus side
    // and strictly above H on the plus side. If the affine expressions
    // are in the opposite order throughout V, at least one is absent.
    bool order(Gap &g, const Region &V, I l1, I l2, Arc H, int skip = -1) {
        ++orders;
        if (++stepsTaken > 150) {
            ++limited;
            return true;
        }
        if ((skip != 0 && !run(g, 0, l1, H)) || (skip != 1 && !run(g, 1, l2, H)))
            return false;
        if (sold[0].empty() || sold[1].empty())
            return true;
        Hit t{-1, -1};
        for (int u : sold[0])
            if (u % 2) {
                auto a = g.range[u / 2];
                auto k = divfloor(a.mid() - H.mid() + half, N);
                if (a.r - k * N - H.l >= l1 || a.l - k * N < H.l - H.width() - N / 6)
                    continue;
                for (int v : sold[1])
                    if (v % 2) {
                        auto b = g.range[v / 2];
                        auto m = divfloor(b.mid() - H.mid() + half, N);
                        if (H.r - (b.l - m * N) >= l2 || b.r - m * N > H.r + H.width() + N / 6)
                            continue;
                        auto [x, y] = g.xy[u / 2];
                        auto [z, w] = g.xy[v / 2];
                        Ray R{x - z, w - y, -17 * (k - m)};
                        if (!V.positive(-R)) {
                            t = {u, v};
                            break;
                        }
                        if (V.split(R) && !cut)
                            cut = R;
                    }
                if (t.u >= 0)
                    break;
            }
        if (t.u < 0)
            return true;
        ++branches;
        for (int j = 0; j < 2; j++) {
            int u = j ? t.v : t.u;
            ban[j][u] = 1;
            auto buf = sold[1 - j];
            bool res = order(g, V, l1, l2, H, 1 - j);
            sold[1 - j] = std::move(buf);
            ban[j][u] = 0;
            if (res)
                return true;
        }
        return false;
    }
    // Upper bound for the excess of the allowed arc over a half turn.
    // All computations use N ticks per turn. No trigonometric library calls.
    I sin_ratio(I top, I f = 0) {
        ck(0 <= f && f <= dg && dg <= N / 4 && top >= 0 && 10000 * top <= 1685 * N);
        return top + I((Z(10) * top * (dg * dg - f * f) + N * N - 1) / (N * N));
    }
    bool ypart(Gap &g, Arc T, I lo, I hi, I alpha, I ng, I backward = 0) {
        ++calls;
        I bor = N / 4 - (alpha + 1) / 2 - 2;
        if (bor < 0)
            bor = 0;
        bool b = g.run([&](int u) {
            Arc z = g.range[u / 2] + (u % 2 ? -T : T) - Arc{lo / 2, (hi + 1) / 2};
            if (mod(z.l + bor - 1, N) + z.width() < 2 * bor - 1)
                return false;
            if (ng > 0)
                for (int k : g.cols[u])
                    if (Pforbid(1, g.range[k / 2], ng) ||
                        (backward > 0 && Pforbid(-1, g.range[k / 2], backward)))
                        return false;
            return true;
        });
        return b;
    }
    // Check endpoints for which the integer lift exists. In this function
    // lm and lp refer to the minus and plus endpoint, respectively.
    bool valid(const Region &V, Arc H, I lm, I lp, I high) {
        auto a = V.bounds(1, 0), b = V.bounds(0, 1);
        I F = b.r - a.l, AD = 2 * (a.l + b.l) - N,
          lneed = max({F - H.l, min(2 * a.r, max(H.r, 2 * a.r - H.l)), N - b.l - 2 * a.l,
                       a.r + 2 * b.r - N});
        I need = max({F, 2 * (a.r + b.r) - N});
        lneed = min(lneed, max(need, 2 * a.r - H.l));
        if (lp >= need && H.l >= 2 * a.r && H.r <= 2 * a.l + lp)
            return false;
        if (lp >= need && H.l >= N - b.l && H.r <= N - b.r + lp)
            return false;
        // lm=ell_minus lp=ell_plus
        if (H.r <= (lp >= need ? 2 * a.l + lp : max(2 * a.l, lp))) {
            // Continuous run of occupied rows at the last full Y vertex.
            if (29 * a.r <= 2 * N) {
                ++longArc;
                return false;
            }
            if (lm >= lneed && H.r <= AD)
                return false;
            if (lp >= lneed && H.l >= 2 * a.r)
                return false;
            if (lm >= lneed && lp >= lneed) {
                ++joint;
                if (AD >= high)
                    return false;
                if (H.l >= N - max(lp, lm) - (b.l - a.r))
                    return false;
                if (2 * AD >= N + high - 2 * (b.l - a.r))
                    return false;
            }
        } else if (H.l > 2 * a.r && H.l >= N - lm + 2 * a.r)
            return false;
        return true;
    }
    I block[8]{}, joint = 0, longArc = 0;
    I circ = 0, attempt = 0, concentrated = 0, means = 0;
    // Test whether the segments joining S to S+C and T to T+F
    // (mod 2A) miss a common point. bad lists forbidden open intervals for S.
    bool flow(I Hlo, I Hhi, I w, I Flo, I Clo, I Chi, Arc a, Arc b, vector<Arc> &bad) {
        ++attempt;
        I Dlo = a.l + 2 * b.l - N, Dhi = a.r + 2 * b.r - N;
        I Zlo = half - b.r;
        Hlo = max(Hlo, a.l + Dlo);
        Hhi = min(Hhi, 2 * a.r);
        I threshold = a.r + w - Zlo;
        // Only use this test if beta=w-Z<A, with A bounded away from zero.
        if (w >= a.l + Zlo || Hhi + threshold >= 5 * a.l || Clo < 12 * a.r / 10)
            return false;
        I U = Hhi + w - Zlo, R = half + w - Flo;
        I m = divfloor((Clo + Chi) / 2 + a.mid(), 2 * a.mid());
        I p = 2 * m * a.l - Chi, q = 2 * m * a.r - Clo;
        if (p < -a.l / 2 || q > a.l)
            return false;
        vector<Arc> band;
        auto add = [&](I l, I r, I dlo, I dhi) {
            if (l > r)
                return;
            l += min(0LL, dlo);
            r += max(0LL, dhi);
            for (int k = -3; k <= 3; k++) {
                Arc z =
                    Arc{l, r} + Arc{min(2 * k * a.l, 2 * k * a.r), max(2 * k * a.l, 2 * k * a.r)};
                if (z.r >= 0 && z.l <= 2 * a.l)
                    band.push_back(z);
            }
        };
        add(Hlo, R, Dlo - q, Dhi - p);
        I L = 0;
        for (auto [l, r] : bad) {
            if (l >= L)
                add(L, min(l, U), -q, -p);
            L = max(L, r);
        }
        add(L, U, -q, -p);
        sort(band.begin(), band.end(), [](Arc x, Arc y) { return x.l < y.l; });
        I mark = 0;
        for (auto [l, r] : band) {
            if (l > mark)
                break;
            mark = max(mark, r);
        }
        if (mark < 2 * a.l) {
            if (q <= 0 || p * 2 >= Dhi) {
                ++circ;
                return true;
            }
            // no circulation forces S into [0,beta] and [H,H+beta].
            // Each of these must contain (D+k)/2 points by the midpoint identity.
            I be = w - Zlo;
            I rho = max(0LL, p), kmin = rho;
            if (Dhi > 2 * rho)
                kmin = Dhi * rho / (Dhi - 2 * rho);
            if (Hlo > threshold && Clo > threshold) {
                ++concentrated;
                return true;
            }
            auto len = [&](I l, I r) { return r < l ? 0LL : (r - l) * 1002 + N; };
            auto cap = [&](I l, I r) {
                I val = 0;
                for (auto [u, v] : bad) {
                    if (u >= l)
                        val += len(l, min(r, u));
                    l = max(l, v);
                }
                return val + len(l, r);
            };
            I cap1 = cap(0, be - rho), cap2 = cap(Hlo + rho, U);
            if (2 * min(cap1, cap2) < 1002 * (Dlo + kmin)) {
                ++means;
                return true;
            }
        }
        return false;
    }
    // The first lift T=H/2 puts the translated zero at b0+N/2,
    // since the left end of the positive arc is N/4-w/2+f/2-T.
    // The lift T=H/2+N/2 puts it at b0. T denotes the geometric angle.
    bool trap(const Region &V, Arc H, Arc T, I lo, I hi, I w, I lm, I lp, I gap, I j, I dmin) {
        auto a = V.bounds(1, 0), b = V.bounds(0, 1);
        const I r = half + w, Flo = b.l - a.r, Fhi = b.r - a.l, Chi = N - b.l - 2 * a.l,
                Clo = N - b.r - 2 * a.r;
        I need = max(Fhi, 2 * (a.r + b.r) - N);
        I low = 2 * (a.l + b.l) - N;
        if (r + max({H.r - low, 2 * a.r - H.l, need}) >= N &&
            r + max({H.r, 2 * a.r - H.l, Fhi}) >= N)
            return false;
        bool smallH = H.r <= (lp >= need ? 2 * a.l + lp : max(2 * a.l, lp));
        bool hasT = smallH && lm >= min(max({Fhi - H.l, 2 * a.r, Chi}), max(need, 2 * a.r - H.l));
        if (hasT && r - Flo < H.l) {
            ++block[0];
            return true;
        }
        if (H.r + r - (N - b.l) < 0) {
            ++block[1];
            return true;
        }

        ck(T.width() > 0 && (T.r <= half || T.l >= half));
        const bool second = T.r <= half;
        I rowL = N / 4 + w / 2 + divfloor(H.l - hi, 2);
        I rowR = N / 4 + (w + 1) / 2 + divfloor(H.r - lo + 1, 2);
        lo = max(lo, gap);
        I floor = max(r - Flo + a.r + 2 * b.r - N, H.r + w + b.r - half + a.r);
        I ceil = Flo + min(H.l, a.l);
        if (hasT && second && !V.positive({-5, 0, 17})) {
            I v = rowL + b.l - half, VV = rowR + b.r - half;
            I cursor = max({0LL, VV - Clo, VV + 2 * b.r - N, H.r + w + b.r - half - a.l});
            if (cursor < min(Clo, v + lo - 2 * a.r + Clo)) {
                ++block[6];
                return true;
            }
        }
        if (j == 2 && second) {
            I baseL = rowL + b.l - half + a.l, baseR = rowR + b.r - half + a.r;
            // Q(base-i) = 1 requires L(-i)=1 or L(A-i)=1.
            I l = max({baseR - ceil, a.r - lo, ceildiv(35 * ceildiv(hi, 2), 100)});
            I r = min({baseL - floor, a.l, (65 * dmin) / 100});
            if (1002 * (r - l) > N) {
                ++block[7];
                return true;
            }
        }
        if (hasT || (lo * 10 > N && a.l * 10 > N)) {
            // S and S+C are positive labels. All six positions in L must avoid the gap.
            vector<Arc> F;
            for (auto t : {Arc{0, 0}, Arc{Clo, Chi}})
                for (auto z : {Arc{0, 0}, a, -b}) {
                    auto v = t + z;
                    for (int k = -2; k <= 2; k++) {
                        I l = rowR + (second ? half : 0) - v.l + k * N,
                          r = rowL + (second ? half : 0) + lo - v.r + k * N;
                        if (l < r)
                            F.push_back({l, r});
                    }
                }
            if (hasT && a.l > N / 22) {
                for (int j = 1; j <= 4; j++) {
                    // S + 2j A in V whenever S+2jA < C+2A
                    I upper = Clo - (2 * j - 2) * a.r;
                    if (upper <= 0)
                        break;
                    for (auto zz : {Arc{0, 0}, a, -b}) {
                        auto z = zz + Arc{2 * j * a.l, 2 * j * a.r};
                        for (int k = -1; k <= 1; k++) {
                            I l = rowR + (second ? half : 0) - z.l + k * N,
                              r = min(upper, rowL + (second ? half : 0) + lo - z.r + k * N);
                            if (l < r)
                                F.push_back({l, r});
                        }
                    }
                }
            }
            sort(F.begin(), F.end(), [](Arc x, Arc y) { return x.l < y.l; });
            if (hasT && flow(H.l, H.r, w, Flo, Clo, Chi, a, b, F))
                return true;
            auto len = [&](I l, I r) { return r < l ? 0LL : (r - l) * 1002 + N; };
            I L = 0, U = H.r + r + b.r - N, cap = 0;
            for (auto [l, r] : F) {
                if (l >= L)
                    cap += len(L, min(l, U));
                L = max(L, r);
            }
            cap += len(L, U);
            if (cap < 1002 * (a.l + 2 * b.l - N)) {
                ++block[4];
                return true;
            }
        }
        if (j == 0 && a.l * 1002 >= 16 * N) {
            bool below_three_steps =
                smallH && (6 * a.r <= N || (hasT && lp >= min(max({Fhi - H.l, 2 * a.r, Chi}),
                                                              max(need, 2 * a.r - H.l))));
            I b1 = rowL, b2 = rowR;
            if (second) {
                b1 += b.l - half;
                b2 += b.r - half;
            }
            if ((below_three_steps || a.r <= 3 * dmin) && floor <= b1 && b2 + a.r < ceil) {
                ++block[5];
                return true;
            }
        }
        if (second) {
            if (hasT && H.l > rowR + b.r - half && r - Flo < rowL + b.l - half + lo) {
                ++block[0];
                return true;
            }
            if (max<I>(0, 1002 * (floor - (rowL + b.l - half + a.l))) + N <
                1002 * min(lo - a.r, ceil - (rowR + b.r - half + a.r))) {
                ++block[3];
                return true;
            }
            return false;
        }
        if (max<I>(0, 1002 * (floor - rowL)) + N < 1002 * min(lo, ceil - rowR)) {
            ++block[2];
            return true;
        }
        if (hasT && H.l + a.l > rowR && r - Flo + a.r < rowL + lo) {
            ++block[0];
            return true;
        }
        if (Clo > rowR - a.l && H.r + r - 2 * a.l < rowL + lo &&
            a.r - lo < min(Clo, 2 * a.l - Chi)) {
            ++block[1];
            return true;
        }
        return false;
    }
    static I ceildiv(I a, I b) {
        ck(a >= 0 && b > 0);
        return (a + b - 1) / b;
    }
    // f=J/p in [lo,hi]. j=3 represents every J>=3. For J=2
    // split into the cases p=23 and p>=29 (parameter pp).
    // p,m then lp,lm bound L_minus and L_plus from below.
    // hp,hm are the corresponding upper bounds.

    bool yband(Gap &g, const Region &V, Arc H, Arc T, I p, I m, I hp, I hm, I lo, I hi, I j,
               int pp = 0) {
        auto a = V.bounds(1, 0);
        if (j == 2 && !pp) {
            return yband(g, V, H, T, p, m, hp, hm, lo, hi, j, 23) ||
                   yband(g, V, H, T, p, m, hp, hm, lo, hi, j, 29);
        }
        I dmin = 0, dmax = min(delta, (N - p - m) / 3 + 1);
        if (pp) {
            dmax = min(dmax, ceildiv(N, pp));
            if (pp == 23)
                dmin = max(dmin, N / 23);
        }
        I upper, lower, ng;
        if (j <= 2) {
            I K = j == 2 ? 5 : 3;
            dmin = max(dmin, (N - hp - hm) / K);
            dmax = min(dmax, ceildiv(dg, j + 1));
            if (j) {
                dmin = max(dmin, lo / j);
                dmax = min(dmax, ceildiv(hi, j));
            }
            lo = max(lo, dmin * j);
            hi = min(hi, dmax * j);
            upper = K * dmax;
            lower = 3 * dmin;
            ng = (j + 1) * dmin;
        } else {
            dmax = min({dmax, ceildiv(hi, 3), dg - lo, ceildiv(dg, 4)});
            upper = min({hi + 3 * dmax, dg + 2 * dmax, ceildiv(7 * hi, 4), ceildiv(3 * dg, 2)});
            lower = 3 * dmin;
            ng = max({lo + dmin, N - hp - hm - 2 * dmax, (N - hp - hm) * 2 / 3});
        }
        if (dmin > dmax || lo > hi || ng > dg || N - p - m < lower)
            return false;
        I need = N - upper, lp = max(p, need - hm), lm = max(m, need - hp);
        if (lp > hp || lm > hm || !valid(V, H, lp, lm, upper))
            return false;
        auto b = V.bounds(0, 1);
        I req = min(max({b.r - a.l - H.l, 2 * a.r, N - b.l - 2 * a.l}),
                    max({b.r - a.l, 2 * (a.r + b.r) - N, 2 * a.r - H.l}));
        if (H.r <= max(2 * a.l, lm) && min(lp, lm) >= req) {
            I AD = 2 * (a.l + b.l) - N;
            if (j <= 2) {
                dmin = max(dmin, AD / (j == 2 ? 5 : 3));
                ng = max(ng, (j + 1) * dmin);
                if (dmin > dmax || ng > dg)
                    return false;
            } else
                ng = max(ng, AD * 2 / 3);
        }
        I top = min({half - lp, half - lm, (upper + 1) / 2});
        if (top < 0)
            return false;
        I alpha = sin_ratio(top);
        I ww = sin_ratio(top, lo);
        if (trap(V, H, T, lo, hi, ww, lp, lm, ng, j, dmin))
            return false;
        if (!ypart(g, T, lo, hi, ww, ng, j == 0 ? ng : 0))
            return false;
        if (j == 2 && !ypart(g, T, 0, 0, alpha, dmin, dmin))
            return false;
        if (j >= 3 && !ypart(g, T, 0, dmax, alpha, dmin))
            return false;
        if (lp > p || lm > m) {
            stepsTaken = 0;
            if (!order(g, V, lp, lm, H))
                return false;
        }
        if (hi - lo > max(N / prec, 2 * H.width())) {
            I z = (lo + hi) / 2;
            return yband(g, V, H, T, p, m, hp, hm, lo, z, j, pp) ||
                   yband(g, V, H, T, p, m, hp, hm, z, hi, j, pp);
        }
        return true;
    }
    bool Yjoint(Gap &g, const Region &V, Arc H, I lp, I lm, I hp, I hm) {
        I low = max(I(0), N - hp - hm - 3 * delta);
        if (low > dg)
            return false;
        for (I m : {0LL, half}) {
            Arc T{H.l / 2 + m, (H.r + 1) / 2 + m};
            for (int j : {0, 1, 2, 3})
                if (yband(g, V, H, T, lp, lm, hp, hm, low, dg, j))
                    return true;
        }
        return false;
    }
    // p and m are lower bounds for the two one-sided forbidden lengths.
    // An inconclusive local search can only enlarge the upper bounds.
    bool solve(Gap &g, const Region &V, I p, I m, Arc H) {
        stepsTaken = 0;
        if (!valid(V, H, p, m, N - S) || !order(g, V, p, m, H))
            return false;
        I hp = ip, hm = im;
        if (H.width() <= N / 16) {
            auto mx = [&](int j, I lo, I hi) {
                if (run(g, j, hi, H))
                    return hi;
                while (hi - lo > N / prec) {
                    I v = (lo + hi) / 2;
                    if (run(g, j, v, H))
                        lo = v;
                    else
                        hi = v;
                }
                return hi;
            };
            hp = mx(0, p, hp);
            if (hp + m < S && !run(g, 1, S - hp, H))
                return false;
            hm = mx(1, max(m, S - hp), hm);
            if (hp + hm < S)
                return false;
            p = max(p, S - hm);
            m = max(m, S - hp);
            stepsTaken = 0;
            if (!valid(V, H, p, m, N - S) || !order(g, V, p, m, H))
                return false;
            if (!Yjoint(g, V, H, p, m, hp, hm))
                return false;
        }
        if (H.width() > N / prec) {
            return solve(g, V, p, m, {H.l, H.mid()}) || solve(g, V, p, m, {H.mid(), H.r});
        }
        for (int i = 0; i < 2; i++)
            for (int u : sold[i])
                if (!cut && u % 2 == 0) {
                    auto l = g.range[u / 2];
                    if (!l.width())
                        continue;
                    auto [x, y] = g.xy[u / 2];
                    Ray R{x, -y, -17 * divfloor(l.mid() + half, N)};
                    if (V.split(R))
                        cut = R;
                }
        return true;
    }
    bool feasible(Gap &g, const Region &V, I G) {
        g.set(V);
        g.maxsteps = budget;
        for (auto &v : ban)
            v.assign(g.cn, 0);
        dg = G;
        auto trygap = [&](I start) {
            I lo = 0, hi = start;
            while (hi - lo > N / prec) {
                I v = (lo + hi) / 2;
                if (g.trial(v, 0))
                    lo = v;
                else
                    hi = v;
            }
            return hi;
        };
        auto a = V.bounds(1, 0), b = V.bounds(0, 1);
        dg = min(trygap(dg), 2 * (a.r + b.r) - N);
        ck(dg > 0 && dg <= N / 4);
        delta = min(dg, ceildiv(N, p0));
        S = N - max(3 * delta, min(ceildiv(5 * dg, 3), dg + 2 * delta));
        auto lim = [&](int j, I l, I h) {
            auto q = [&](I d) { return run(g, j, d, {0, N}); };
            if (!q(l))
                return I(0);
            if (q(h))
                return h;
            while (h - l > N / prec) {
                I v = (l + h) / 2;
                if (q(v))
                    l = v;
                else
                    h = v;
            }
            return h;
        };
        ip = lim(0, S - half, half);
        if (!ip)
            return false;
        im = lim(1, S - ip, half);
        if (!im)
            return false;
        ip = lim(0, S - im, ip);
        if (!ip || ip + im < S)
            return false;
        I s = ip + im - S;
        int k = min<I>(steps, 1 + prec * s / N);
        for (int i = 0; i < k; i++) {
            I low = S - im + s * i / k, hi = S - im + s * (i + 1) / k;
            for (I h = 0; h < N; h += N / 4) {
                cut = {};
                if (solve(g, V, low, S - hi, {h, h + N / 4}))
                    return true;
            }
        }
        return false;
    }
    void scan(const Region &V, I G, int dep = 0) {
        ck(dep < 200);
        ++cells;
        if (!V.dim() && V.point().h < 1002)
            return;

        auto a = V.bounds(1, 0), b = V.bounds(0, 1);
        I W = max(a.width(), b.width());
        bool done = W <= (N >> depth);
        int useR = (W > N / 24 ? 2 : W > N / 100 ? 3 : done ? r : min(r, 5));
        auto &g = get(V, useR);
        if (!feasible(g, V, G))
            return;
        auto G1 = dg;
        if (done && !cut) {
            if (depth == 9) {
                again.push_back(V);
                return;
            }
            open++;
            cout << "open " << V.dim() << " G " << dg << " bounds " << ip << " " << im;
            for (auto p : V.v)
                cout << " " << p.x << " " << p.y << " " << p.h;
            cout << "\n";
            return;
        }
        auto z = cut ? cut : a.width() >= b.width() ? Ray{F, 0, -a.mid()} : Ray{0, F, -b.mid()};
        ck(V.split(z));
        V.divide(z, [&](auto &U, int) { scan(U, G1, dep + 1); });
    }
    void all() {
        Region::start().divide({0, 2, -17}, [&](const Region &v, int axis) {
            if (axis < 0)
                v.divide({100, 0, -17}, [&](const Region &w, int side) {
                    if (side >= 0)
                        scan(w, g0);
                });
        });
        r = 10;
        budget = 8000;
        depth = 11;
        prec = 2048;
        cout << "second pass " << again.size() << endl;
        for (auto &v : again)
            scan(v, g0);
        cout << "long interval " << longArc << " flow tests " << attempt << " sign " << circ
             << " half " << concentrated << " means " << means << endl;
        cout << "p >= " << p0 << " cut 100 joint tests " << joint << " exclusions";
        for (I i : block)
            cout << " " << i;
        cout << endl;
        cout << "outer cells " << cells << " local tests " << calls << " orders " << orders
             << " branches " << branches << " order limits " << limited << " open " << open << endl;
        ck(open == 0 && cells > 0);
    }
};
int main() {
    Both verify;
    verify.all();
}
