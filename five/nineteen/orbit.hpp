#pragma once
// An independent disjunctive test for coverage of an arbitrary point on the
// boundary. All rejections use integer inequalities. Guidance may be inexact.
#include "project.hpp"
#ifdef P19_LABELS
#include "labels.hpp"
#endif
#if defined(P19_WALK) && !DIRECT
#include "walk.hpp"
#endif
#include <sstream>
#include <string>
#include <iostream>
#include <iomanip>
#include <tuple>

using Bands = vector<Arc>;
constexpr int DEN = 64;
constexpr I STEP = F / DEN;
inline double steps(I x) {
    return double(x) / F;
}
struct Sample {
    int k = 0; // from kth vertex in units of 1/DEN, or relative to the X chart
    I base = 0, rem = 0;
    bool X = false;
    // vertices of P and of P' differ by ell, a half-integer.
    Sample(int kk, bool xx, int parity) : k(kk), X(xx) {
        I start = parity * (DEN / 2);
        I j = divfloor(k - start, DEN);
        base = j * F + start * STEP;
        rem = k - start - j * DEN;
    }
    I mean(I a, I b) const { return (a * (DEN - rem) + b * rem) / DEN; }
    I fac(I w, int e) const {
        return rem ? mean(co(w - e * base), co(w - e * (base + F))) : co(w - e * base);
    }
};
inline bool eqcut(Cut a, Cut b) {
    return a.x == b.x && a.y == b.y && a.z == b.z && a.v == b.v;
}
struct CenterPoint {
    I a = 0, b = 0, c = 0;
    explicit CenterPoint(const Poly &p) {
        ck(!p.V.empty() && p.V.size() < 100000);
        for (auto &v : p.V)
            a += v.a, b += v.b, c += v.c;
        I n = p.V.size();
        a /= n;
        b /= n;
        c /= n;
    }
    I eval(Cut p) const { return p.x * a + p.y * b + p.z * c - p.v * W; }
};
// A failed query proves that one of the cuts in "why" has to hold, on D.
// An empty list therefore proves the domain infeasible.
struct Why {
    vector<Cut> v;
    void add(Cut p) {
        for (auto z : v)
            if (eqcut(p, z))
                return;
        v.push_back(p);
    }
};
struct Search : Logic {
#ifdef P19_LABELS
    Labels labels;
    bool feasible_labels(){
        for(auto &s:labels.sets){
            why->v.clear();
            bool pass=false;
            for(auto &b:s.live)
                if(block({{-U,0,0,-b.low*(U/Z0)},{},0})&&block({b.plane,{},0})){
                    pass=true;break;
                }
            if(!pass)return false;
        }
        why->v.clear();
        return true;
    }
#endif
    Gap &g;
    Arc t;
    I w0, G;
    int d = 0, parity = 0;
    bool radial = false;
    I bans[20]{};
    const Poly *dom = nullptr;
    const CenterPoint *ctr = nullptr;
    Why *why = nullptr;
    Sample src{0, false, 0};
    bool vertex = false, full = false, force = false;
    int m = 0;
    I margin = 0;
    vector<int> memo, seen;
    int serial = 0;
    vector<int> whole;
    I attempts = 0;
#ifdef P19_REDUCE
    int mirror_side = 0;
    bool fixed_axis = false;
#ifdef P19_AXIS
    int axis = 0;
#endif
    bool mirror_ban(int u) const {
#ifdef P19_AXIS
        if (!mirror_side || !vertex || !src.X || !(u & 1) || axis != u / 2)
            return false;
        Arc w = t + t + g.range[axis] + 2 * src.base;
        I k = divfloor(w.l, N);
        return w.r <= (k + 1) * N && mirror_side == (k % 2 ? -1 : 1);
#else
        if (!mirror_side || !vertex || !src.X || !(u & 1) || mirror_side * src.base <= 0)
            return false;
        Arc theta = t + t + g.range[u / 2];
        if (!fixed_axis)
            return theta.forbidden(F / 32);
        // The same axis at every contact: s = a - b.
        auto [i, j] = xy[u / 2];
        return i == 1 && j == 1 && theta.forbidden(F / 2);
#endif
    }
#endif
    Search(int r, Gap &grid) : Logic(r, grid.fold), g(grid), memo(cn + n / 2), seen(cn + n / 2) {
        ck(grid.cn == cn && grid.n == n && grid.mid == mid);
    }
#if defined(P19_WALK) && !DIRECT
    Walk *walk=nullptr;
    bool stepColumn(Arc a,int e){
        ck(vertex&&!src.X&&m>0);
        Arc w=e>0?a:-a;
        if(bans[m]>=0&&(w-t+e*src.base).forbidden(bans[m]))return false;
        if(radial)return block({Circle::dot(d,w-t+e*src.base,-co(src.base)),{},0});
        if(!planes(a,1,false,[this](Test z){return block(z);}))return false;
        return planes(w-t,e,true,[this](Test z){return block(z);});
    }
#endif
    // Basic halfplanes of the target polygon, for an arbitrary source point.
    template <class Predicate> bool planes(Arc a, int e, bool toX, Predicate pass) const {
        if (a.width() >= 3 * F)
            return true;
        I z = a.mid(), h = delta(max(a.r - z, z - a.l));
        if (h > U)
            return true;
#ifdef P19_FAST
        // For disjunctive queries we can skip any number of tests. If the
        // candidate lies close to a side, try its nearest support first.
        // Forced clipping still checks every side.
        int first=0,count=19;
        if(!force){
            constexpr double iw=1./W,iu=1./U,ir=19.0/6.283185307179586;
            double a=ctr->a*iw,x=ctr->b*iw,y=ctr->c*iw;
            double l=src.fac(0,1)*iu-(src.X?x:a);
            double r=e*(src.fac(N/4,1)*iu-(src.X?y:0));
            double cs=co(z)*iu,sn0=sn(z)*iu;
            double u=l*cs-r*sn0+(toX?x:a);
            double v=r*cs+l*sn0+(toX?y:0.);
            if(u*u+v*v<.98635*.98635)return true;
            first=int(floor(atan2(v,u)*ir+((toX?w0:(1-parity)*D2)?0.:.5)));
            first=(first+19)%19;count=1;
        }
        for(int di=0;di<count;di++){
            int l=first+di;
#else
        for (int l = 0; l < 19; l++) {
#endif
            I w = l * F + (toX ? w0 : (1 - parity) * D2), E = w - z;
            I K = src.fac(E, e);
            Cut p{toX ? 0 : co(w), toX ? co(w) : 0, toX ? sn(w) : 0, H() - K};
            if (src.X) {
                p.y -= co(E);
                p.z -= e * sn(E);
            } else
                p.x -= co(E);
            if (!force && ctr->eval(p) <= margin + W * 32)
                continue;
            Cut k{0, 0, 0, src.fac(E - N / 4, e)};
            if (src.X) {
                k.y = sn(E);
                k.z = -e * co(E);
            } else
                k.x = sn(E);
            if (!pass(Test{p, k, h}))
                return false;
        }
        return true;
    }
    bool block(Test z) {
#ifdef P19_FAST
        if(ctr->eval(z.p)<=margin)return true;
#endif
        Cut a = z.rough();
        if (ctr->eval(a) > margin && dom->range(a).first > 0)
            return false;
        Cut b = z.relax(*dom);
        if (ctr->eval(b) <= margin)
            return true;
        if (dom->range(b).first <= 0)
            why->add(b);
        return false;
    }
    bool allowed(int u) {
        if (seen[u] == serial)
            return memo[u];
        seen[u] = serial;
        memo[u] = possible(u);
        return memo[u];
    }
    // Cancel the exact zero-order displacement on a supporting line.
    // For a Y source both the image and its conjugate must lie in P.
    bool chord(Arc s, bool reflect) {
        I base = src.base;
        if (!reflect) {
            I k = divfloor(s.l, N);
            if (s.r > (k + 1) * N || (s.r == s.l && !mod(s.l, N)))
                return true;
            s = s + (-k * N);
        } else if (src.X)
            s = s + t + t;
        for (int i : {-1, 1}) {
            if (src.rem && i < 0)
                continue;
            I w = base + i * (F / 2), e = 1;
            Arc q;
            if (!reflect)
                q = (-s) + (2 * w - N / 2);
            else {
                Arc z = s + 2 * w;
                I u = divfloor(z.l, N);
                if (z.r > (u + 1) * N || (!src.X && z.r == z.l && !mod(z.l, N)))
                    continue;
                e = u % 2 ? 1 : -1;
                q = (-s) + (N / 2);
            }
            I E = q.mid() / 2, h = delta((max(q.r - 2 * E, 2 * E - q.l) + 1) / 2);
            if (h > U)
                continue;
            Cut p{0, 0, 0, -e * src.fac(E, 1)}, k{0, 0, 0, e * src.fac(E - N / 4, 1)};
            if (src.X) {
                p.y = -e * co(E);
                p.z = -e * sn(E);
                k.y = e * sn(E);
                k.z = -e * co(E);
            } else {
                p.x = -e * co(E);
                k.x = e * sn(E);
            }
            if (!block(Test{p, k, h}))
                return false;
        }
        return true;
    }
    bool radialColumn(int u) {
        int e = u % 2 ? -1 : 1;
        Arc s = g.range[u / 2];
        if (e < 0)
            s = -s;
        if (!src.X)
            return block({Circle::dot(d, s - t + e * src.base, -co(src.base)), {}, 0});
        for (int i : cols[u]) {
            Arc y = g.range[i / 2] + t + src.base;
            if (!block({Circle::form(Circle::low(y), -co(src.base), -sn(src.base)), {}, 0}))
                return false;
        }
        if (!u)
            return true;
        Arc shift = s;
        if (e < 0)
            shift = shift - t - t + (-2 * src.base);
        I k = divfloor(shift.l, N);
        if (shift.r <= (k + 1) * N && (shift.width() || mod(shift.l, N))) {
            Arc q = shift + (-k * N);
            Arc w{q.l / 2, (q.r + 1) / 2};
            return block({Circle::dot(d, w + (src.base + N / 4)), {}, 0});
        }
        return block({Circle::dot(d, shift + src.base, 0, -co(src.base), -sn(src.base)), {}, 0});
    }
    bool possible(int u) {
#ifdef P19_REDUCE
        if (mirror_ban(u))
            return false;
#endif
        if (!radial && src.X && !chord(g.range[u / 2], u % 2))
            return false;
        if (!radial && !src.X)
            for (int i : cols[u])
                if (!chord(g.range[i / 2], false) || !chord(g.range[i / 2], true))
                    return false;
        if (vertex && !src.X) {
            Arc s = g.range[u / 2];
            if (u & 1)
                s = -s;
            if (bans[m] >= 0 && (s - t + ((u & 1) ? -src.base : src.base)).forbidden(bans[m]))
                return false;
            for (int i : cols[u])
                if (i < 2) {
                    Arc c = s + ((u & 1) ? -src.base : src.base);
                    for (int f : whole)
                        if ((t - c + f * D2).forbidden(F))
                            return false;
                }
        }
        if (vertex && src.X) {
            if (u & 1) {
                if (full && (t + t + g.range[u / 2] + 2 * src.base).forbidden(F))
                    return false;
            } else if ((abs(src.base) == d * (F / 2)) && G <= N / 2 && d >= 5) {
                I z = 2 * d * F - N / 2;
                Ray r;
                if (!g.permit(u / 2, src.base < 0 ? z : 0, src.base < 0 ? 0 : z, r))
                    return false;
            }
        }
        for (int i : cols[u]) {
            int k = i / 2, id = cn + k;
            if (seen[id] != serial) {
                seen[id] = serial;
                Arc s = g.range[k];
                bool ok = true;
                if (vertex && !src.X) {
                    Ray r;
                    ok = g.permit(k, (m + 1) * F, m ? 0 : F, r);
                }
                if (!radial && ok && (src.X || k != 0))
                    ok = planes(src.X ? s + t : s, 1, false, [this](Test a) { return block(a); });
                memo[id] = ok;
            }
            if (!memo[id])
                return false;
        }
        if (radial)
            return radialColumn(u);
        if (src.X && !u)
            return true;
        int e = (u & 1) ? -1 : 1;
        Arc s = g.range[u / 2];
        if (e < 0)
            s = -s;
        if (!src.X)
            s = s - t;
        else if (e < 0)
            s = s - t - t;
        return planes(s, e, true, [this](Test a) { return block(a); });
    }
    bool dfs(int depth) {
        if (++visits > maxsteps || depth > 1000)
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
        auto pos = log.size();
        for (int u : rows[x])
            if (!off[u] && allowed(u)) {
                if (occupy(u) && dfs(depth + 1))
                    return true;
                back(pos);
            }
        return false;
    }
    bool tryPoint(Sample s, bool isvertex = false, bool complete = false, int index = 0, int demand = -1) {
        ck(serial < 2000000000);
        serial++;
        ++attempts;
        src = s;
        vertex = isvertex;
        full = complete;
        m = index;
        force = false;
#if defined(P19_WALK) && !DIRECT
        if(vertex&&!src.X&&walk&&walk->j==m&&walk->enabled)
            if(!walk->run([this](Arc a,int e){return stepColumn(a,e);}))return false;
#endif
        fill(off.begin(), off.end(), 0);
        fill(st.begin(), st.end(), 0);
        fill(deg.begin(), deg.end(), 3);
        st[0] = st[1] = 1;
        need[0] = 0;
        need[1] = 1;
        size = 2;
        visits = 0;
        log.clear();
        if (demand < -1) {
            int i = 2 * (-demand - 1);
            ck(i >= 2 && i + 1 < mid);
            st[i] = st[i + 1] = 1;
            need[2] = i;
            need[3] = i + 1;
            size = 4;
        }
        if (s.X && (!allowed(0) || !occupy(0)))
            return false;
        if (demand >= 0 && !(s.X && demand == 0) && (!allowed(demand) || !occupy(demand)))
            return false;
        return dfs(0);
    }
    bool impose(Poly &p, Sample s, int u) {
        src = s;
        force = true;
        auto add = [&](Test z) { return p.clip(z.relax(p)); };
        for (int i : cols[u]) {
            Arc a = g.range[i / 2];
            if (!s.X && !i)
                continue;
            if (!planes(src.X ? a + t : a, 1, false, add))
                return false;
        }
        if (s.X && !u)
            return true;
        Arc a = g.range[u / 2];
        if (u & 1)
            a = -a;
        if (!s.X)
            a = a - t;
        else if (u & 1)
            a = a - t - t;
        return planes(a, u & 1 ? -1 : 1, true, add);
    }
};
#ifdef P19_RETURN
#include "return.hpp"
#endif
struct Cover {
    const Model &M;
    const Region &V;
    Search &h;
    int ell = 0;
    I used = 0, cap = 60;
    int budget = 180;
    bool hit = false;
    double candidate[3]{};
    vector<int> seeds;
    int last = -1;
    Cover(const Model &m, const Region &v, Search &x) : M(m), V(v), h(x) {}
    void init(Arc t, I G, int res) {
        h.t = t;
        h.G = G;
        h.d = M.d;
        h.parity = M.e;
        h.w0 = (1 - M.d % 2) * D2;
        h.maxsteps = budget;
        h.margin = SLACK * W;
        h.whole.clear();
        for (int j : M.A)
            h.bans[j] = Circle::ban(M.e, G, M.d, j);
        // No w_g vanishes if the bounding disk has radius < 1 and an
        // endpoint at distance > 1 from p_g is also an X contact.
        for (int g : M.B)
            if (M.complete(g, G))
                h.whole.push_back(g);
        seeds.clear();
        ell = M.forms.front().ell;
        if (M.forms.size() != 1 || !res)
            return;
        for (int i = 0; i <= 19 * DEN / 2; i += DEN / 2)
            seeds.push_back(i);
        for (int n = 4; n <= res; n *= 2)
            for (int i = 1; i < 19 * n / 2; i += 2)
                seeds.push_back(i * DEN / n);
    }
    Sample X(int g) const { return {g * (DEN / 2), true, M.d % 2}; }
    Sample Y(int j) const { return {-j * (DEN / 2), false, M.e}; }
    bool setup(Poly &p, Center c) {
        I f = Circle::slope(M.e, h.G);
        auto a = V.bounds(1, 0), b = V.bounds(0, 1);
        if (!DIRECT && !M.J && a.r <= F / 5 && b.l >= 10 * F && b.r <= 10 * F + F / 4) {
            Arc k = Arc{F, 2 * b.r - N} - h.t;
            if (h.radial) {
                if (!p.clip(Circle::dot(M.d, k, -co(0))))
                    return false;
            } else {
                h.src = Y(0);
                h.force = true;
                if (!h.planes(k, 1, true, [&](Test z) { return p.clip(z.relax(p)); }))
                    return false;
            }
        }
        if (h.radial) {
            ck(M.d >= 3 && h.G <= N / 2);
            for (int g : M.B) {
                I x = co(g * D2), y = sn(g * D2);
                if (!p.clip(Circle::form(f, -x, -y)))
                    return false;
                for (int i : h.cols[0]) {
                    I q = Circle::low(h.g.range[i / 2] + h.t + g * D2);
                    if (!p.clip(Circle::form(q, -x, -y)))
                        return false;
                }
            }
            return true;
        }
        if (!p.clip({-U, 0, 0, -c.l * (U / Z0)}) || !p.clip({U, 0, 0, c.r * (U / Z0)}))
            return false;
        for (int g : M.B) {
            if (!circle(p, h.G, g * D2) || !p.clip({f, -co(g * D2), -sn(g * D2), 48}))
                return false;
            if (!h.impose(p, X(g), 0))
                return false;
        }
        for (int j : M.A) {
#if defined(P19_WORD) && !DIRECT
            // At the upper endpoint, the previous step is +a, the next
            // one is -b. Both P and M occur at -2(a+b).
            if (shortSpan(V, j)) {
                int col = 2 * h.loc(-2, 2);
                if (!h.impose(p, Y(j), col) || !h.impose(p, Y(j), col + 1))
                    return false;
            }
#endif
            if (!j && a.r <= F && !h.impose(p, Y(j), 2 * h.loc(0, -1)))
                return false;
            if (j && b.r <= (j + 1) * F)
                for (int i : {2 * h.loc(-1, 0), 2 * h.loc(0, 1) + 1})
                    if (!h.impose(p, Y(j), i))
                        return false;
        }
        return true;
    }
    bool proof(int key, Why &e) {
        h.why = &e;
        e.v.clear();
        if (key < 0) {
            int i = -key - 1;
            if (i < int(M.A.size())) {
                int j = M.A[M.A.size() - 1 - i];
#ifdef P19_LABELS
                if(!j&&!h.radial&&!h.feasible_labels())return true;
#endif
                return !h.tryPoint(Y(j), true, false, j);
            }
            int g = M.B[i - M.A.size()];
            bool full = h.G <= N / 2 && M.d + abs(g) >= 8 && M.complete(g, h.G);
            return !h.tryPoint(X(g), true, full);
        }
        ck(!h.radial);
        if (h.tryPoint({key, false, M.e}))
            return false;
        if (h.tryPoint({key - ell * (DEN / 2), true, M.d % 2}))
            return false;
        return key == 19 * DEN / 2 || key == 0 || !h.tryPoint({-key - ell * (DEN / 2), true, M.d % 2});
    }
    bool branch(Poly &p, int depth) {
        if (++used > cap || depth > 95) {
            hit = true;
            return true;
        }
        CenterPoint center(p);
        h.ctr = &center;
        h.dom = &p;
        Why e, best;
        int reason = -2;
        auto probe = [&](int key) {
            if (!proof(key, e))
                return 0;
            if (e.v.empty())
                return -1;
            if (best.v.empty() || e.v.size() < best.v.size()) {
                reason = key;
                best.v.swap(e.v);
            }
#ifdef P19_EARLY
            return int(best.v.size() <= P19_EARLY);
#else
            return int(best.v.size() == 1);
#endif
        };
        int done = 0;
        if (last >= 0)
            done = probe(last);
        for (int j = 1; !done && j <= int(M.A.size() + M.B.size()); j++)
            done = probe(-j);
        if (!h.radial)
            for (int k : seeds)
                if (!done && k != last)
                    done = probe(k);
        if (done < 0)
            return false;
#ifdef P19_RETURN
        if (!h.radial && best.v.empty()) {
            Return rec(h,M);
            if (rec.find(best,V) && best.v.empty())
                return false;
        }
#endif
        if (best.v.empty()) {
            candidate[0] = double(center.a) / W;
            candidate[1] = double(center.b) / W;
            candidate[2] = double(center.c) / W;
            return true;
        }
        if (reason >= 0)
            last = reason;
        sort(best.v.begin(), best.v.end(), [&](Cut a, Cut b) { return center.eval(a) > center.eval(b); });
        for (size_t j = 0; j < best.v.size(); j++) {
            Cut z = best.v[j];
            if (j + 1 == best.v.size())
                return p.clip(z) && branch(p, depth + 1);
            Poly a = p;
            if (a.clip(z) && branch(a, depth + 1))
                return true;
            if (!p.clip(-z))
                return false;
        }
        ck(false);
        return true;
    }
    bool run(Arc t, I G, int res, Center c) {
#ifdef P19_DRIFT
        auto a = V.bounds(1, 0), b = V.bounds(0, 1);
        I A = (a.mid() + D2) / F, B = (b.mid() + D2) / F;
        I w = max({A * F - a.l, a.r - A * F, B * F - b.l, b.r - B * F});
        I narrow = max(2 * F + F / 32, b.r);
        if (c.l <= Z0 / 160 && w <= F / 4 && narrow < G && narrow <= N / 2 && A > 0 && B > 0) {
            I d = gcd(A, B);
            Arc q = V.bounds(B, -A);
            if ((A - B) % (6 * d) || gcd(A / d, 6LL) != 1 || gcd(B / d, 6LL) != 1 ||
                q.l > 0 || q.r < 0) {
                // A high-radius orbit cannot be cut through a gap longer than b.
                Center small = c;
                small.r = min(small.r, Z0 / 160);
                if (part(t, narrow, res, small))
                    return true;
                if (c.r <= Z0 / 160)
                    return false;
                c.l = Z0 / 160;
            }
        }
#endif
        return part(t, G, res, c);
    }
    bool part(Arc t, I G, int res, Center c) {
        used = 0;
        hit = false;
        init(t, G, res);
#ifdef P19_REDUCE
        h.mirror_side = 0;
#endif
#ifdef P19_LABELS
        if(!M.J&&!h.labels.refine(t,h.bans[0],c))return false;
#endif
        if (G <= N / 2 && M.d >= 3) {
            Poly q;
            int save = last;
            last = -1;
            h.radial = true;
            bool ok = setup(q, c) && branch(q, 0);
            last = save;
            h.radial = false;
            if (!ok)
                return false;
            used = 0;
            hit = false;
        }
        Poly p;
        if (!setup(p, c))
            return false;
#ifdef P19_LABELS
        if(!h.labels.clip(p))return false;
#endif
        auto a = V.bounds(1, 0), b = V.bounds(0, 1);
        if (!DIRECT && !M.J && a.l >= F - F / 16 && b.r <= F + F / 16) {
            I r = max(F - a.l, b.r - F);
            // A lifted orbit with A=B=1 needs one occupied position
            // within r/2 of a half-integer and hence a Q mark nearby.
            for (int k = 0; k < 19; k++) {
                I n = k * F + D2, wide = (3 * r + 1) / 2;
                Arc q{n - wide, n + wide};
                Poly z = p;
                h.src = Y(0);
                h.force = true;
                auto add = [&](Test u) { return z.clip(u.relax(z)); };
                if (!h.planes(q, 1, false, add) || !h.planes(q + a, 1, false, add) ||
                    !h.planes(q - b, 1, false, add) || !h.planes(q - t, 1, true, add))
                    continue;
                if (branch(z, 0))
                    return true;
            }
            return false;
        }
        bool short_a = a.r <= F / 16;
#ifdef P19_REDUCE
        short_a |= M.J > 0 && a.l >= F - F / 16 && a.r <= F + F / 16;
#endif
        if (!DIRECT && short_a && b.l >= F - F / 16 && b.r <= F + F / 16) {
            // The small |v| cube cannot support a directed cycle. The
            // four complementary closed regions include their boundaries.
            for (int i : {-1, 1})
                for (int j = 0; j < 2; j++) {
                    Poly z = p;
                    if (z.clip({0, j ? i * U : 0, j ? 0 : i * U, -U / 256}) && branch(z, 0))
                        return true;
                }
            return false;
        }
#ifdef P19_AXIS
        h.axis = h.loc(1, 1);
        for (int side : {-1, 1}) {
            h.mirror_side = side;
            Poly q = p;
            if (branch(q, 0))
                return true;
        }
        return false;
#elif defined(P19_REDUCE)
        h.fixed_axis = M.J == 9;
        if (h.fixed_axis) {
            for (int side : {-1, 1}) {
                h.mirror_side = side;
                Poly q = p;
                if (branch(q, 0))
                    return true;
            }
            return false;
        }
        // The central strip and its two complements cover the entire v-plane.
        constexpr I k = U * 158 / 1000;
        for (int side : {-1, 1}) {
            h.mirror_side = side;
            Poly q = p;
            if (q.clip({0, U, 0, k}) && q.clip({0, -U, 0, k}) &&
                q.clip({0, 0, side * U, 0}) && branch(q, 0))
                return true;
        }
        h.mirror_side = 0;
        for (int side : {-1, 1}) {
            Poly q = p;
            if (q.clip({0, side * U, 0, -k}) && branch(q, 0))
                return true;
        }
        return false;
#endif
        return branch(p, 0);
    }
};
