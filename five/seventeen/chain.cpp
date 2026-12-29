// The two columns on which the zero row depends cannot terminate a
// chain of displacement 2a-b. See 缩减.md, part on (4,8).
#include "project.hpp"
#include <iostream>

struct ChainTest : Logic {
    int J, T;
    ChainTest(int j, int t) : Logic(8), J(j), T(t) { maxsteps = 20000; }
    // label is the nominal step of the translated root (0,8,9).
    // side = 0 permits any error up to 1/4. The two other values
    // require an error of that sign, of magnitude from 1/5 to 1/4.
    void exclude(int label, int side, int dir) {
        int eps = label == 8 ? 1 : 0;
        bool pass = run(
            [&](int u) {
                auto [i, k] = xy[u / 2];
                int base = label + 4 * i - 8 * k;
                if (dir && u % 2 == eps && i == 2 * dir && k == dir)
                    return false;
                if (!label && ((mod(base, 17) == 8 && u % 2) || (!J && mod(base, 17) == 9 && !(u % 2))))
                    return false;
                for (int z : cols[u]) {
                    auto [x, y] = xy[z / 2];
                    int w = mod(label + 4 * x - 8 * y + 8, 17) - 8;
                    if ((!w && side) || (J && w == 1))
                        return false;
                    if ((!J && w * side < 0 && abs(w) == 1) || (J && w == 2 && side < 0))
                        return false;
                }
                int e = (u % 2 ? -1 : 1);
                int w = mod(e * (2 * base - J) - T + 17, 34) - 17;
                return abs(w) > 7 || (abs(w) == 7 && w * e * side >= 0);
            },
            label ? eps : -1);
        cout << J << " " << T << " " << label << " " << side << " " << dir << " " << visits << " " << pass
             << endl;
        ck(!pass);
    }
    void verify() {
        for (int label : {8, 9}) {
            if (J && label == 9)
                continue;
            exclude(label, label == 8 ? 1 : -1, 0);
            for (int dir : {-1, 1})
                exclude(label, 0, dir);
        }
        exclude(0, 0, 0);
    }
};
int main() {
    cout << "J 2t label side forbidden_shift calls open" << endl;
    for (auto [j, t] : {pair{0, 3}, pair{1, 2}, pair{1, 4}})
        ChainTest(j, t).verify();
}
