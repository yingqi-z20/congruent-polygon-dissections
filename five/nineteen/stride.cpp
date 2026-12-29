// A nonzero displacement cannot progress towards the excluded interval forever.
#include "project.hpp"
#include <iostream>

struct Stride : Logic {
    Arc t;
    I width;
    Stride(Arc a, I w) : Logic(7), t(a), width(w) { maxsteps = 20000; }
    // In the original query omit P at every position labelled 11.
    // In a translated query require that P at the marked origin.
    void reject(bool original, int move) {
        int base = original ? 0 : 11;
        bool last = !original && !move;
        Arc error = original ? Arc{-F / 32, F / 32}
                             : last ? Arc{-width, -width / 2} : Arc{-width, width};
        bool possible = run([&](int u) {
            auto [i, j] = xy[u / 2];
            int k = int(mod(base + 4 * i - 8 * j, 19));
            if (!(u % 2) && ((original && k == 11) || (move && i == 2 * move && j == move)))
                return false;
            Arc s = error + (2 * k - 1) * D2;
            if (((u % 2 ? -s : s) - t).forbidden(4 * F))
                return false;
            for (int row : cols[u]) {
                auto [x, y] = xy[row / 2];
                int l = int(mod(base + 4 * x - 8 * y, 19));
                if (l == 1 || (last && (l == 0 || l == 2)) || (original && !l && (x - y) % 6))
                    return false;
            }
            return true;
        }, original ? -1 : 0);
        cout << t.l * 32 / F << ' ' << t.r * 32 / F << ' ' << F / width << ' '
             << base << ' ' << move << ' ' << visits << ' ' << possible << '\n';
        ck(!possible);
    }
    void verify(bool both) {
        reject(true, 0);
        reject(false, -1);
        if (both)
            reject(false, 1);
        reject(false, 0);
    }
};
int main() {
    cout << "32t_min 32t_max reciprocal_width label move visits open\n";
    Stride({-20 * F / 32, 40 * F / 32}, F / 4).verify(true);
    Stride({40 * F / 32, 44 * F / 32}, F / 8).verify(true);
    // Last band requires 2a - b > 0.
    Stride({44 * F / 32, 49 * F / 32}, F / 4).verify(false);
}
