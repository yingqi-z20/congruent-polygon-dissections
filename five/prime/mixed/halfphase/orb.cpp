#include "orbit.hpp"
using namespace Orbit;
int main(int ac, char **av) {
  init();
  int den = atoi(av[1]), R = atoi(av[2]), S = atoi(av[3]);
  bool single = ac > 4 && atoi(av[4]);
  int U = N / den / 2;
  ck(U > 0 && den * U * 2 == N);
  int a, b, z;
  Check g(S, R);
  int i = 0, rem = 0;
  int initmask, k1, k2;
  while (cin >> a >> b >> z >> initmask >> k1 >> k2) {
    auto u = [&](int v) -> Band {
      ck(0 <= v && v < den);
      return {(v * 2 + 1) * U, U};
    };
    Angles x{u(a), u(b), u(z)};
    int l = x.bound(1), r = x.bound(-1);
    int mask = 0;
    for (int t = 0; t < 2; t++) {
      int m = 1 << (2 * t + int(l < r)), other = 1 << (2 * t + int(l >= r));
      if (!(initmask & (m | other)))
        continue;
      if (!(m & initmask)) {
        if (g.solve(x.lift(t), max(l, r)))
          mask |= other;
        continue;
      }
      if (!g.solve(x.lift(t), min(l, r)))
        continue;
      mask |= m;
      if ((other & initmask) &&
          (single || abs(l - r) < 2 || g.solve(x.lift(t), max(l, r))))
        mask |= other;
    }
    i++;
    if (mask) {
      cout << a << " " << b << " " << z << " " << mask << " " << l << " " << r
           << "\n";
      rem++;
    }
    if (!(i % 500))
      cerr << i << " rem " << rem << " " << g.calls << " " << g.leaves << " "
           << double(clock()) / CLOCKS_PER_SEC << "\n";
  }
  cerr << i << " left " << rem << " calls " << g.calls << " leaves " << g.leaves
       << " " << double(clock()) / CLOCKS_PER_SEC << "s\n";
}
