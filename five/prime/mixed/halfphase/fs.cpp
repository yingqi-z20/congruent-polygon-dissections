#include "forced.hpp"
using namespace Orbit;
int main(int ac, char **av) {
  init();
  int den = atoi(av[1]), R = atoi(av[2]), m = atoi(av[3]);
  int a, b, z, mask, l, h;
  Forced g(R);
  auto u = [&](int k) -> Band {
    return {(2 * k + 1) * (N / den / 2), N / den / 2};
  };
  long long n = 0, k = 0;
  while (cin >> a >> b >> z >> mask >> l >> h) {
    Angles x{u(a), u(b), u(z)};
    for (int j = 0; j < 4; j++)
      if (mask >> j & 1) {
        n++;
        if (g.excludes(x.lift(j / 2), 2 * (j % 2) - 1, m))
          mask ^= 1 << j;
        else
          k++;
      }
    if (mask)
      cout << a << " " << b << " " << z << " " << mask << " " << l << " " << h
           << "\n";
  }
  cerr << "remain " << k << " of " << n << "\n";
}
