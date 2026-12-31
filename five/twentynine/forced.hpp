// Fixed trial points and transfers of forced interiors. See 内点传递.md.
#pragma once
#include "collision.hpp"
namespace Collision {
using Recipe = array<int, 63>;
static constexpr Recipe recipes[] = {
#include "forced.inc"
};
struct Path {
  const Recipe &recipe;
  const System &sys;
  size_t at = 8;
  int read(int lo = 0, int hi = 4) {
    ck(at < recipe.size());
    int a = recipe[at++];
    ck(lo <= a && a <= hi);
    return a;
  }
  vector<Cut> build() {
    vector<Cut> failed;
    I x = recipe[6], y = recipe[7];
    ck(abs(x) <= F && abs(y) <= F);
    Word z{{0, x < 0 ? -1 : 1, 0, {0, 0, 0, 0}},
           {1, y < 0 ? -1 : 1, 0, {0, 0, 0, N / 4}}};
    auto test = [&](const Word &w, int n, int s) {
      auto b = sys.plane(w, n, s);
      I c = b[5] + divfloor(b[0] * abs(x) + b[1] * abs(y), F);
      Cut f{b[2] / 4, b[3] / 4, b[4] / 4, -c / 4 + 9};
      f.bound();
      failed.push_back(f);
    };
    auto inside = [&](const Word &w) {
      for (int k = 0; k < 29; ++k)
        test(w, k, -1);
    };
    inside(z);
    for (int i = 0; i < 5; ++i) {
      int j = read(), k = read(-1);
      Word v = sys.moveTo(z, i, j);
      if (k == -1) {
        test(v, read(0, 28), 1);
        continue;
      }
      ck(j != k);
      int l = read();
      Word u = sys.moveTo(v, k, l);
      inside(u);
      for (int h = 0; h < 5; ++h)
        if (h != l) {
          int target = read(), n = read(0, 28);
          test(sys.moveTo(u, h, target), n, 1);
        }
    }
    return failed;
  }
};
struct Trials {
  bool ready = false;
  vector<vector<Cut>> saved;
  void reset() {
    ready = false;
    saved.clear();
  }
  bool test(const Model &M, const Region &V, Arc t, I G, const Poly &p,
            const CenterPoint &ctr, Why &out) {
    if (M.forms.size() != 1 || M.d < 8 || G > N / 2)
      return false;
    if (!ready) {
      ready = true;
      int ell = M.forms.front().ell;
      auto a = V.bounds(1, 0), b = V.bounds(0, 1);
      for (auto &r : recipes) {
        if (M.J != r[0] || M.d != r[1] || mod(ell - r[2], 58))
          continue;
        // The next filter is only for scheduling trials.
        auto near = [](Arc v, I k) {
          return mod(v.mid() - k * D2 + F / 12, N) <= F / 6;
        };
        if (!near(a, r[3]) || !near(b, r[4]) || !near(t, r[5]))
          continue;
        System sys(V, t, ell, M.e);
        Path path{r, sys};
        saved.push_back(path.build());
      }
    }
    for (auto &list : saved) {
      bool ok = true;
      for (auto f : list)
        if (ctr.eval(f) <= SLACK * W) {
          ok = false;
          break;
        }
      if (!ok)
        continue;
      Why why;
      for (auto f : list)
        if (p.range(f).first <= 0)
          why.v.push_back(f);
      why.reduce(p);
      if (out.v.empty() || why.v.size() < out.v.size())
        why.v.swap(out.v);
      return true;
    }
    return false;
  }
};
} // namespace Collision
