// Transfer exclusions in c/x,y/x or in c/(c+x),y/(c+x).
#pragma once
struct Weights {
#ifdef QUARTER
  static bool quarter(const Model &M, const Region &V, Arc t, I G,
                      const Poly &p, const CenterPoint &ctr, Why &out) {
    if (M.forms.size() != 1 || M.J != 0 || M.d != 13 || M.forms[0].ell != 15 ||
        G > N / 2)
      return false;
    auto a = V.bounds(1, 0), b = V.bounds(0, 1);
    static constexpr I table[][6] = {
#include "quarter.inc"
    };
    for (auto &row : table) {
      auto [da, db, dt, cr, yl, yr] = row;
      if (a.l < 2 * F - da || a.r > 2 * F + da || b.l < 14 * F - db ||
          b.r > 14 * F + db || t.l < F - dt || t.r > F + dt)
        continue;
      Cut f[4] = {{0, U, 0, (U + 9) / 10},
                  {-U, cr * (U / F), 0, 0},
                  {0, -yl * (U / F), U, 0},
                  {0, yr * (U / F), -U, 0}};
      bool good = true;
      for (auto k : f)
        if (ctr.eval(k) <= SLACK * W)
          good = false;
      if (!good)
        continue;
      for (auto k : f)
        if (p.range(k).first <= 0)
          out.add(k);
      return true;
    }
    return false;
  }
#endif
  struct Box {
    int mode, e, ell;
    I al, ar, bl, br, tl, tr, cl, cr, yl, yr;
    Cut boundary(int j, bool radial) const {
      I k = j % 2 ? -1 : 1;
      I v = k * (j == 0 ? cl : j == 1 ? cr : j == 2 ? yl : yr) * (U / F);
      I a = j < 2 ? k * U : 0, b = j < 2 ? 0 : k * U;
      // a c + b y <= v (x + mode*c). For radial coordinates use c+x=1.
      return radial ? Cut{a + (1 - mode) * v, 0, b, v}
                    : Cut{a - mode * v, -v, b, 0};
    }
  };
  vector<const Box *> boxes;
  void init(const Model &M, const Region &V, Arc t, I G) {
    static constexpr Box records[] = {
#include "weights.inc"
    };
    boxes.clear();
    if (M.forms.size() != 1 || G > N / 2 || M.d < 8)
      return;
    auto a = V.bounds(1, 0), b = V.bounds(0, 1);
    for (const auto &z : records) {
      if (z.e >= 0 && z.e != M.e)
        continue;
      if (mod(z.ell - M.forms.front().ell, 58) || a.l < z.al || a.r > z.ar ||
          b.l < z.bl || b.r > z.br)
        continue;
      if (mod(t.l - z.tl, N) + t.width() <= z.tr - z.tl)
        boxes.push_back(&z);
    }
  }
  bool exclude(const Poly &p, const CenterPoint &ctr, bool radial,
               Why &out) const {
    const Box *take = nullptr;
    I gap = SLACK * W;
    for (auto z : boxes) {
      I g = I(1) << 61;
      for (int k = (z->cl == 0); k < 4; ++k)
        g = min(g, ctr.eval(z->boundary(k, radial)));
      if (g > gap) {
        gap = g;
        take = z;
      }
    }
    if (!take)
      return false;
    for (int k = (take->cl == 0); k < 4; ++k) {
      Cut f = take->boundary(k, radial);
      if (p.range(f).first <= 0)
        out.add(f);
    }
    return true;
  }
};
