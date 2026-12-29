// Specialise the short-gap test to b = 7a. All choices of t are
// tested over the same interval of a, including the endpoints in t.
#define P17_LINE 1
// The first remote line variants used the old cycle rule. This switch
// reproduces that schedule without depending on header inclusion order.
#ifndef P17_NO_CYCLE
#define P17_REDUCED 1
#endif
#include "orbit.hpp"

struct LineTest {
    int first = 0, second = 0, third = 0;
    bool excluded = false;
    LineTest() {
        Region line{{{1, 7, 1}, {503, 3521, 500}}};
        Gap g(12, line.fold(12));
        g.set(line);
        g.maxsteps = 100000;
        if (g.trial(2 * F, 0))
            return;
        first = g.visits;
        g.mark(F, F);
        Arc t{F / 10, (53 * F + 99) / 100};
        auto pass = [&](Arc arc, int &visits) {
            bool yes = g.run([&](int u) {
                Arc q = g.range[u / 2];
                if (u % 2)
                    q = -q;
                return g.allow(u) && !(q - arc).forbidden(4 * F);
            });
            visits = g.visits;
            return yes;
        };
        excluded = !pass(t, second) && !pass(-t, third);
    }
};
static bool line_excluded(const Region &V, const Bands &B) {
    for (auto [x, y, h] : V.v)
        if (7 * Z(x) != y || x < h || 500 * Z(x) >= 503 * Z(h))
            return false;
    for (auto t : B) {
        auto inside = [](I a, I b) { return 10 * a >= F && 100 * b <= 53 * F; };
        if (!inside(t.l, t.r) && !inside(N - t.r, N - t.l))
            return false;
    }
    static const LineTest proof;
    return proof.excluded;
}
#include "reduced.cpp"
