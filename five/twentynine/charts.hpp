// Only the integer-verified charts for x <= 1/1024 are present here.
#pragma once
inline bool smallCovered(const Model &M, const Region &V, Arc t, I G) {
  if (M.d != 13 || M.J > 1 || M.forms.size() != 1)
    return false;
  struct Chart {
    int j, ell, a, b, twice, n, m, twoG, sign;
  };
  static constexpr Chart records[] = {
#include "charts.inc"
  };
  for (auto z : records) {
    if (M.J != z.j || mod(M.forms[0].ell - z.ell, 58) || G > z.twoG * D2)
      continue;
    Arc a = V.bounds(1, 0), b = V.bounds(0, 1);
    if (a.l < z.a * F - F / z.n || a.r > z.a * F + F / z.n ||
        b.l < z.b * F - F / z.n || b.r > z.b * F + F / z.n)
      continue;
    if (z.sign > 0 ? a.l < z.a * F || b.l < z.b * F
                   : a.r > z.a * F || b.r > z.b * F)
      continue;
    if (mod(t.l - z.twice * D2 + F / z.m, N) + t.width() > 2 * F / z.m)
      continue;
    if (z.b != 16 && !V.zero({z.b, -z.a, 0}))
      continue;
    return true;
  }
  return false;
}
