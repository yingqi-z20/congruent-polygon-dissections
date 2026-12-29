#pragma once

// On d, if q is satisfied, then p is satisfied. It suffices that
// (p.x-b_p) <= lambda (q.x-b_q) holds at all vertices, lambda>=0.
inline bool includes(const Poly &d, Cut p, Cut q) {
    I a = 0, b = 1, c = 1, k = 0;
    I ep = abs(p.x) + abs(p.y) + abs(p.z);
    I eq = abs(q.x) + abs(q.y) + abs(q.z);
    for (auto &v : d.V) {
        I x = v.approx(p) + ep, y = v.approx(q) - eq;
        if (y > 0) {
            if (x > 0 && Z(a) * y < Z(b) * x) {
                a = x;
                b = y;
                if (Z(a) * k > Z(b) * c)
                    return false;
            }
        } else if (y < 0) {
            if (x > 0)
                return false;
            if (Z(x) * k > Z(y) * c) {
                c = -x;
                k = -y;
                if (Z(a) * k > Z(b) * c)
                    return false;
            }
        } else if (x > 0)
            return false;
    }
    return true;
}
struct Why {
    vector<Cut> v;
    void add(Cut p) {
        for (auto u : v)
            if (eqcut(p, u))
                return;
        v.push_back(p);
    }
    void reduce(const Poly &d) {
        if (v.size() <= 1 || v.size() > 64)
            return;
        size_t len = 0;
        for (size_t j = 0; j < v.size(); ++j) {
            Cut q = v[j];
            bool keep = true;
            for (size_t i = 0; i < len;) {
                if (includes(d, v[i], q)) {
                    keep = false;
                    break;
                }
                if (includes(d, q, v[i]))
                    v[i] = v[--len];
                else
                    ++i;
            }
            if (keep)
                v[len++] = q;
        }
        v.resize(len);
    }
};
