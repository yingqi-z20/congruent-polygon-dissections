// Optional reductions, used only after stage 7 in the mixed run.
#define P17_REDUCED 1
#include "orbit.hpp"
static_assert(!DIRECT);

// Test one open rectangle in (a,b), with the whole closed t interval.
// No identifications between lattice sites are needed.
static bool wide_test(int &visits) {
    Region box{{{2, 17, 2}, {21, 170, 20}, {42, 341, 40}, {40, 341, 40}}};
    Arc t{7 * F / 20, (51 * F + 99) / 100};
    Gap g(10, {});
    g.set(box);
    g.mark(F, F);
    bool pass = g.run([&](int u) {
        Arc q = g.range[u / 2];
        if (u % 2)
            q = -q;
        return g.allow(u) && !(q - t).forbidden(7 * D2);
    });
    visits = g.visits;
    return !pass;
}
static bool wide_excluded(const Region &V, I G, const Bands &B) {
    if (G > 6 * F)
        return false;
    for (auto [x, y, h] : V.v)
        if (x <= h || 20 * Z(x) >= 21 * Z(h) || 2 * Z(y) < 17 * Z(h) || 40 * Z(y) >= 341 * Z(h))
            return false;
    // b = 17/2 is impossible since h*b/17 is a unit mod 6 and 6 divides h.
    for (auto t : B)
        if (20 * t.l < 7 * F || 100 * t.r > 51 * F)
            return false;
    static int visits = 0;
    static const bool excluded = wide_test(visits);
    return excluded;
}
#include "sweep.cpp"
