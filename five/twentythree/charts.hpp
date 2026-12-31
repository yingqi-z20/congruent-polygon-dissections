#pragma once
// Only the verified charts are generated. Return 2 for a complete exclusion,
// 1 for x <= 1/1024, 0 if no certificate was found for this entire box.
inline int chart(const Model &M, const Region &V, Arc t, I G) {
  struct Entry {
    I j, A, B, T, n, m, twoG, ell, small;
  };
  static constexpr Entry data[] = {
#include "charts.inc"
  };
  Arc a = V.bounds(1, 0), b = V.bounds(0, 1);
  if (M.forms.size() != 1)
    return 0;
  for (const auto &e : data) {
    if (e.j != M.J || (e.j == 2 ? 9 : 10) != M.d || G > e.twoG * D2)
      continue;
    if (e.ell && mod(M.forms[0].ell - e.ell, 46))
      continue;
    if (a.l < e.A * F - F / e.n || a.r > e.A * F + F / e.n ||
        b.l < e.B * F - F / e.n || b.r > e.B * F + F / e.n)
      continue;
    if (mod(t.l - e.T * D2 + F / e.m, N) + t.width() > 2 * F / e.m)
      continue;
    if (!e.j && e.A == 1 && e.B == 12 && (a.l < e.A * F || b.l < e.B * F))
      continue;
    if (((!e.j && e.A == 5 && e.B == 10) || e.A == e.B) &&
        (a.r > e.A * F || b.r > e.B * F))
      continue;
    return e.small ? 1 : 2;
  }
  return 0;
}
