// Diagnostic only. Recompute all images from the original five maps.
#include "collision.hpp"
#include <complex>
#include <iostream>
#include <random>
using Real = long double;
using C = complex<Real>;
static C R(Real a) { return polar(1.L, 2 * acosl(-1.L) * a / 29); }
int main() {
  const Real H0 = real(R(.5L));
  mt19937 rng(99646);
  int valid = 0, built = 0, trials = 0, checked = 0;
  for (int n = 0; n < 24000; n++) {
    I a = 2 * F + 20000 + rng() % 32000, b = a + N / 2,
      t = 2660000 + rng() % 210000;
    I w = 2 + rng() % 180;
    Region v{{{a - w, b - w, F}, {a + w, b + w, F}}};
    Collision::System sys(v, {t - w, t + w}, 17, 1);
    sys.build();
    ck(sys.certify());
    built++;
    Real c = Real(10000 + rng() % 5700) / 1000000;
    Real x = Real(46000 + rng() % 31000) / 1000000;
    Real y = -Real(850 + rng() % 1530) / 1000000;
    if (n % 2) {
      c = .01078930L;
      x = .04927409L;
      y = -.00134853L;
    }
    auto eval = [&](const Collision::Coeff &f) {
      return (f[0] * c + f[1] * x + f[2] * y + f[3]) / Collision::Q;
    };
    Real u = eval(sys.xi), vv = eval(sys.eta);
    bool good = true;
    for (auto f : sys.bad)
      if (f.x * c + f.y * x + f.z * y <= f.v)
        good = false;
    if (good)
      valid++;
    if (u <= 0 || fabsl(vv) >= 1.L / 16) {
      ck(!good);
      continue;
    }
    for (int e1 : {-1, 1})
      for (int e2 : {-1, 1}) {
        C v0(c, 0), v1 = R(8.5L) * C(x, y),
                    rot = R(8.5L - Real(t + e2 * w) / F);
        C d[5] = {v0, v0, v0, v1, conj(v1)};
        C g[5] = {R(Real(a + e1 * w) / F), R(-Real(b + e1 * w) / F), C(1, 0),
                  rot, conj(rot)};
        auto refl = [](int i, C z) { return (i == 2 || i == 4) ? conj(z) : z; };
        auto pred = [&](C z, int i) { return refl(i, (z - d[i]) / g[i]); };
        auto fwd = [&](C z, int i) { return d[i] + g[i] * refl(i, z); };
        auto f = [&](C z, int i, int j) { return fwd(pred(z, i), j); };
        C z = R(11) * C(u, vv), q = f(z, 3, 0), s = f(q, 4, 1);
        ck(abs(f(s, 1, 4) - q) < 1e-12L);
        int cnt = 0;
        auto test = [&](C point, int normal, int sign) {
          auto r = sys.rows.at(cnt++);
          Real val = sign * (real(point * conj(R(normal))) - H0);
          Real low =
              (r[0] * u + r[1] * vv + r[2] * c + r[3] * x + r[4] * y + r[5]) /
              U;
          ck(val >= low - 1.e-13L);
          if (good)
            ck(val > 0);
          checked++;
        };
        test(f(z, 0, 3), 15, 1);
        test(f(z, 2, 1), 1, 1);
        test(s, 28, -1);
        test(f(z, 1, 3), 4, 1);
        test(f(z, 4, 1), 25, 1);
        test(f(s, 0, 3), 3, 1);
        test(f(s, 2, 3), 6, 1);
        test(f(s, 3, 1), 6, 1);
        test(f(s, 4, 0), 26, 1);
        for (int j = 0; j < 29; j++) {
          test(z, j, -1);
          if (j != 28)
            test(s, j, -1);
        }
        ck(cnt == 66);
        trials++;
      }
  }
  ck(valid > 0);
  cout << "built " << built << " valid " << valid << " corners " << trials
       << " inequalities " << checked << endl;
}
