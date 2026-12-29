// Integer support test for 4 <= A < 512, A/δ in (1/2, 8).
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using namespace std;
using I = long long;
using Z = __int128;
constexpr I Q = I(1) << 17;
struct Check {
    I A, K, h;
    I visits = 0, leaves = 0, opens = 0;
    // If the error times h is less than one, a nonzero offset can
    // only occur at an integral multiple of h/p. Then 3 divides h/p.
    bool possible(I i, I low, I high) {
        if (i == 0)
            return true;
        I u = i * low, v = i * high, w = A * Q;
        Z num = Z(132) * K * K * i * (u + 2 * w), den = Z(100) * low * h;
        I rem = u % w, dist = max(I(0), min(rem, w - rem - (v - u)));
        if (Z(dist) * h * den > num * w)
            return false;
        if (num >= den)
            return true;
        for (I d = 3; d <= i; d += 3)
            if (i % d == 0 && low * d <= w && w <= high * d)
                return true;
        return false;
    }
    void scan(I l, I r) {
        ++visits;
        // Bound g <= A + b + 1, using b <= 0.35 D.
        if (100 * A * (K - 2) * Q > (135 * A + 100) * r)
            return;
        vector<bool> ok(A + 1);
        I count = 0;
        for (int i = 0; i <= A; i++) {
            ok[i] = possible(i, l, r);
            count += ok[i];
        }
        if (10 * (2 * count - 1) < 3 * A)
            return;
        // The j in [1,A] with neither j nor j-A possible force empty residues.
        bool left = false;
        for (I D = 3; D < A; D += 3) {
            if (l >= 5 * Q && D * l >= 2 * A * Q)
                continue;
            I n = min(2 * D + 1,
                      max(I(0), (502 * K * A * Q + 1000 * l - 500 * l * (3 * A - D)) / (1000 * l)));
            I b = (12 * A * n) / (h - 20 * A);
            if (20 * b > 7 * D)
                throw logic_error("density");
            if ((A + b + 1) * r < (K - 2) * A * Q)
                continue;
            if (2 * count - 1 < A - ((A + D - 1) / D) * b)
                continue;
            vector<bool> bad(D);
            I z = 0;
            for (int i = 1; i <= A; i++)
                if (!ok[i] && !ok[A - i] && !bad[i % D]) {
                    bad[i % D] = true;
                    if (++z > b)
                        break;
                }
            if (z > b)
                continue;
            left = true;
            if (r - l <= 1) {
                if (opens < 12)
                    cout << "open " << A << " " << K << " " << D << " n " << n << " b " << b << " low "
                         << l << " high " << r << " ok " << count << "\n";
                ++opens;
                return;
            }
            break;
        }
        if (!left) {
            ++leaves;
            return;
        }
        I m = (l + r) / 2;
        scan(l, m);
        scan(m, r);
    }
    void run() {
        for (A = 4; A < 512; A++)
            if (A % 3) {
                h = max(I(1002), 100 * A);
                for (K = 3; K <= 13; K += 2)
                    scan(Q / 2, 8 * Q);
            }
        cout << "visits " << visits << " leaves " << leaves << " open " << opens << endl;
        if (opens || !leaves)
            throw logic_error("unresolved arms");
    }
};
int main() {
    Check t;
    t.run();
}
