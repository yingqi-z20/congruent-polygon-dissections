#pragma once
#include "shape.hpp"
struct Circle {
    // f is a lower bound for (1-|w|)/c. A closer outer normal can improve
    // the unit disk estimate cos(G/2).
    static I slope(int parity, I G) {
        I ans = co((G + 1) / 2) - 2;
        int k = 1 - parity;
        while ((k + 1) * F < G)
            k += 2;
        I x = co(k * D2) - 2;
        if (x >= 0)
            ans = max(ans, x * U / (H() + 2));
        return ans;
    }
    static I ban(int parity, I G, int d, int j) {
        I f = slope(parity, G);
        if (f <= 0)
            return -1;
        // Test normals in the cone of the two endpoints. The angle in
        // question is the direction of the unit vector, before translation.
        for (int k = d - 1; k >= 0; k -= 2) {
            if (f * (co(k * D2) - 2) > U * (co(d * D2) + 2))
                return (k + 1) * D2;
        }
        I rhs = (co(j * D2) + 2) * (co(d * D2) + 2);
        for (int k = 4 * d; k > 0; k--) {
            if (f * (co(k * F / 8) - 2) > rhs)
                return k * F / 8;
        }
        return -1;
    }
    static I low(Arc a) {
        if (a.width() >= N || mod(N / 2 - a.l, N) <= a.width())
            return -U;
        return min(co(a.l), co(a.r)) - 2;
    }
    // c,x,y divided by c+x. The second polytope variable is unused.
    static Cut form(I a, I b, I d, I err = 48) { return {a - b, 0, d, -b + err}; }
    static Cut dot(int d, Arc w, I a = 0, I b = 0, I z = 0) {
        I l = low(w + (-N / 4)), r = -low(w + N / 4);
        I m = (l + r) / 2;
        I q = (r - m) * (co(d * D2) + 2) / (sn(d * D2) - 2) + 1;
        return form(a, b + low(w) - q, z + m);
    }
};
