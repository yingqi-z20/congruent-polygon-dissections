#pragma once
// A point in the mother chart or in the X chart. All terms are unit
// rotations of 1, c, v, or conjugate(v). Negation is a half turn.
struct Moving {
    struct Term {
        Arc theta;
        int type;
    };
    array<Term, 5> value{};
    int n = 0;
    void add(int type, I theta = 0) {
        ck(n < 5);
        value[n++] = {{theta, theta}, type};
    }
    Moving turn(Arc w, int e = 1) const {
        Moving p = *this;
        for (int j = 0; j < n; j++) {
            auto &z = p.value[j];
            if (e < 0) {
                z.theta = -z.theta;
                if (z.type >= 2)
                    z.type = 5 - z.type;
            }
            z.theta = z.theta + w;
        }
        return p;
    }
    Moving inY(Arc s) const {
        Moving p = turn(s);
        p.add(1);
        return p;
    }
    Moving inX(Arc s, int e, Arc t) const {
        Moving p = turn((e > 0 ? s : -s) - t, e);
        p.add(2);
        return p;
    }
    Cut plane(I w, bool out) const {
        I err = 4;
        Cut p{0, 0, 0, H()};
        for (int j = 0; j < n; j++) {
            auto [q, k] = value[j];
            I a = q.mid();
            I radius = max(q.r - a, a - q.l);
            err += (2 + delta(min(radius, N))) * (k >= 2 ? 6 : 1);
            if (k == 0)
                p.v -= co(a - w);
            if (k == 1)
                p.x += co(a - w);
            if (k >= 2) {
                p.y += co(a - w);
                p.z += (k == 2 ? -1 : 1) * sn(a - w);
            }
        }
        if (out)
            p = -p;
        p.v += err;
        return p;
    }
    I normal(const CenterPoint &c, I w0) const {
        // Only a proposal. A false result always needs an integer inequality.
        double x = 0, y = 0;
        for (int j = 0; j < n; j++) {
            auto [q, k] = value[j];
            double cs = co(q.mid()), ss = sn(q.mid());
            double a = k == 0 ? W : k == 1 ? c.a : c.b;
            double b = k < 2 ? 0 : k == 2 ? c.c : -c.c;
            x += cs * a - ss * b;
            y += cs * b + ss * a;
        }
        return w0 + F * llround(atan2(y, x) * (19.0 / 6.283185307179586) - double(w0) / F);
    }
};
struct Return {
    Search &h;
    const Model &M;
    Why cuts;
    Return(Search &h, const Model &m) : h(h), M(m) {}
    bool allow(Cut f) {
        f.bound();
        if (h.ctr->eval(f) <= h.margin)
            return true;
        if (h.dom->range(f).first <= 0)
            cuts.add(f);
        return false;
    }
    bool inside(const Moving &p, I w0) { return allow(p.plane(p.normal(*h.ctr, w0), false)); }
    bool outside(const Moving &p, I w0) {
        for (int i = 0; i < 19; i++)
            if (allow(p.plane(w0 + i * F, true)))
                return true;
        return false;
    }
    bool child(const Moving &z, bool x) {
        auto &g = h.g;
        g.maxsteps = h.maxsteps;
        ++h.attempts;
        return g.run(
            [&](int u) {
                if (!inside(z.inX(g.range[u / 2], u % 2 ? -1 : 1, h.t), h.w0))
                    return false;
                for (int row : g.cols[u])
                    if (!inside(z.inY(g.range[row / 2]), (1 - M.e) * D2))
                        return false;
                return true;
            },
            x ? 0 : -1);
    }
    bool conflict(bool fromX, int g, int u) {
        cuts.v.clear();
        h.why = &cuts;
        Moving z;
        z.add(0, g * D2);
        z.add(fromX ? 2 : 1, N / 2);
        if (fromX)
            z = z.turn(h.t);
        bool toX = u >= 0;
        Moving q = toX ? z.inX(h.g.range[u / 2], u % 2 ? -1 : 1, h.t) : z.inY(h.g.range[-u - 1]);
        if (outside(q, toX ? h.w0 : (1 - M.e) * D2))
            return false;
        Sample root(g * (DEN / 2), fromX, fromX ? M.d % 2 : M.e);
        bool full = fromX && h.G <= N / 2 && M.d + abs(g) >= 8 && M.complete(g, h.G);
        if (h.tryPoint(root, true, full, fromX ? 0 : -g, u))
            return false;
        I w = M.forms.front().ell * D2;
        if (!toX) {
            for (int sign : {1, -1}) {
                Moving x = q.turn({-w, -w}, sign);
                x.add(2, N / 2);
                if (child(x.turn(h.t), true))
                    return false;
            }
            return true;
        }
        Moving y = q.turn({w, w});
        y.add(1, N / 2);
        if (child(y, false))
            return false;
        Moving x = q.turn({-2 * w, -2 * w}, -1);
        x.add(2, N / 2);
        return !child(x.turn(h.t), true);
    }
    bool slice(Why &best, const Region &V) {
        bool positive = V.zero({4, 2, -19});
        if (!positive && !V.zero({2, 4, -19}))
            return false;
        Arc u = positive ? V.bounds(1, 0) : V.bounds(0, -1);
        I p = positive ? N : -N;
        I e = max(abs(6 * u.l - p), abs(6 * u.r - p));
        if (e > F / 16)
            return false;
        for (int j : M.A) {
            Moving z;
            z.add(0, -j * D2);
            z.add(1, N / 2);
            for (int n = 0; n <= 32; n++) {
                I w = j * D2 + N / 12 + (n % 2 ? -(n + 1) / 2 : n / 2) * (F / 64);
                Arc s{w - e - 1, w + e + 1};
                cuts.v.clear();
                bool pass = false;
                for (Arc q : {s, s + N / 2, s + u, s + u + N / 2})
                    if (child(z.turn(q), false)) {
                        pass = true;
                        break;
                    }
                if (!pass) {
                    if (cuts.v.empty() || best.v.empty() || cuts.v.size() < best.v.size())
                        best.v.swap(cuts.v);
                    if (best.v.size() <= 1)
                        return true;
                }
            }
        }
        return !best.v.empty();
    }
    bool find(Why &best, const Region &V) {
        if (M.forms.size() != 1)
            return false;
        if (slice(best, V))
            return true;
        for (bool fromX : {true, false})
            for (bool toX : {true, false})
                for (int j : (fromX ? M.B : M.A))
                    for (int u = (toX ? (fromX ? 1 : 0) : 1); u < (toX ? h.cn : h.mid / 2); u++) {
                        if (conflict(fromX, fromX ? j : -j, toX ? u : -u - 1)) {
                            if (cuts.v.empty() || best.v.empty() || cuts.v.size() < best.v.size())
                                best.v.swap(cuts.v);
                            if (best.v.size() <= 1)
                                return true;
                        }
                    }
        return !best.v.empty();
    }
};
