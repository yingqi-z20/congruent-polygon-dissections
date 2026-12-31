#pragma once
struct Harmonic {
  struct Range {
    I ell, al, ar, bl, br, tl, tr, ql, qr, yl, yr;
    // The complement has four closed half-spaces. q=c/(c+x)>0.
    Cut cut(int side, bool radial) const {
      I l = side == 0 ? ql : side == 1 ? qr : side == 2 ? yl : yr;
      I k = side % 2 ? -1 : 1;
      I u = side < 2 ? k * U : 0, w = side < 2 ? 0 : k * U, v = k * l * (U / F);
      return radial ? Cut{u, 0, w, v} : Cut{u - v, -v, w, 0};
    }
  };
  vector<const Range *> candidates;
  void init(const Model &M, const Region &V, Arc t, I G) {
    static constexpr Range table[] = {
#include "directions.inc"
    };
    candidates.clear();
    if (M.forms.size() != 1 || M.d < 4 || G > N / 2)
      return;
    auto a = V.bounds(1, 0), b = V.bounds(0, 1);
    for (auto &z : table) {
      if (mod(z.ell - M.forms[0].ell, 46) || a.l < z.al || a.r > z.ar ||
          b.l < z.bl || b.r > z.br)
        continue;
      if (mod(t.l - z.tl, N) + t.width() > z.tr - z.tl)
        continue;
      candidates.push_back(&z);
    }
  }
  bool exclude(const Poly &p, const CenterPoint &u, bool radial, Why &e) const {
    I best = SLACK * W;
    const Range *take = nullptr;
    for (auto z : candidates) {
      I distance = I(1) << 62;
      for (int j = int(z->ql == 0); j < 4; j++)
        distance = min(distance, u.eval(z->cut(j, radial)));
      if (distance > best) {
        best = distance;
        take = z;
      }
    }
    if (!take)
      return false;
    for (int j = int(take->ql == 0); j < 4; j++) {
      Cut x = take->cut(j, radial);
      if (p.range(x).first <= 0)
        e.add(x);
    }
    return true;
  }
};
