// Regression only. All actual exclusions use the integer path inequalities.
#define FORCED_PATH
#include "orbit.hpp"
#include <complex>
#include <random>
using Real = long double;
using C = complex<Real>;
static C R(Real t) { return polar(1.L, 2 * acosl(-1.L) * t / 29); }
int main() {
  mt19937 rng(597021);
  int count = 0, groups = 0, checked = 0;
  Real H0 = R(.5L).real();
  for (auto &rec : Collision::recipes) {
    int e = rec[0] % 2;
    for (int run = 0; run < 48; ++run) {
      I d = 1 + rng() % 1200;
      auto trial = [&](int i) {
        return rec[i] * D2 + int(rng() % 14000) - 7000;
      };
      I a = trial(3), b = trial(4), t = trial(5);
      Region v{{{a - d, b - d, F},
                {a + d, b - d, F},
                {a + d, b + d, F},
                {a - d, b + d, F}}};
      int ell = mod(rec[2], 58);
      Collision::System sys(v, {t - d, t + d}, ell, e);
      Collision::Path path{rec, sys};
      auto cuts = path.build();
      ++groups;
      Real c = Real(rng() % 200000) / 1000000,
           x = Real(rng() % 900000) / 1000000;
      Real y = x * (int(rng() % 2001) - 1000) / 1000;
      for (auto aa : {a - d, a + d})
        for (auto bb : {b - d, b + d})
          for (auto tt : {t - d, t + d}) {
            ++count;
            C T = R(rec[2] / 2.L) * C(x, y), Q = R(rec[2] / 2.L - Real(tt) / F);
            C u[5] = {R(Real(aa) / F), R(-Real(bb) / F), 1, Q, conj(Q)};
            C v[5] = {c, c, c, T, conj(T)};
            auto sw = [](C z, int i) {
              return (i == 2 || i == 4) ? conj(z) : z;
            };
            auto move = [&](C z, int i, int j) {
              return v[j] + u[j] * sw(sw((z - v[i]) / u[i], i), j);
            };
            size_t pos = 0;
            auto test = [&](C z, int side, int sign) {
              Real actual = sign * (real(z / R(side + (1 - e) / 2.L)) - H0);
              auto k = cuts.at(pos++);
              Real bound = 4 * (k.x * c + k.y * x + k.z * y - k.v) / U;
              ck(actual >= bound - 1e-12L);
              ++checked;
            };
            auto inner = [&](C z) {
              for (int n = 0; n < 29; n++)
                test(z, n, -1);
            };
            C z = C(rec[6], rec[7]) / Real(F);
            inner(z);
            int n = 8;
            for (int i = 0; i < 5; ++i) {
              int j = rec.at(n++), k = rec.at(n++);
              C w = move(z, i, j);
              if (k < 0) {
                test(w, rec.at(n++), 1);
              } else {
                int l = rec.at(n++);
                C z1 = move(w, k, l);
                ck(j != k && abs(move(z1, l, k) - w) < 1e-12L);
                inner(z1);
                for (int h = 0; h < 5; ++h)
                  if (h != l) {
                    int m = rec.at(n++), side = rec.at(n++);
                    test(move(z1, h, m), side, 1);
                  }
              }
            }
            ck(pos == cuts.size());
          }
    }
  }
  cout << "recipes " << size(Collision::recipes) << " boxes " << groups
       << " corners " << count << " inequalities " << checked << endl;
}
