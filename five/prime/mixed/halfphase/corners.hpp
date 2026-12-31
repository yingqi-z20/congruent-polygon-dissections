#pragma once
#include "poly.hpp"
#include <set>
void validate(const Region &c, const Region &parent, W cut, W plane) {
  // Work from the previous region's supporting planes and the new cut.
  set<array<L, 4>> v;
  for (auto p : c.p)
    v.insert({p.x, p.y, p.z, p.w});
  set<array<L, 4>> u;
  vector<W> f = parent.f;
  f.push_back(cut);
  if (!(plane == W{}))
    f.push_back(-plane);
  for (int i = 0; i < int(f.size()); ++i)
    for (int j = 0; j < i; ++j)
      for (int k = 0; k < j; ++k) {
        auto a = f[i], b = f[j], d = f[k];
        L t = a.at(b.cross(d));
        if (!t)
          continue;
        W r =
            b.cross(d).mul(-a.w) + d.cross(a).mul(-b.w) + a.cross(b).mul(-d.w);
        r.w = t;
        r = r.reduce();
        if (all_of(f.begin(), f.end(), [&](W y) { return y.at(r) >= 0; }))
          u.insert({r.x, r.y, r.z, r.w});
      }
  assert(u == v);
}
