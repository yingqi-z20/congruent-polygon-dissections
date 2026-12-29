#include "coaxis_planes.hpp"
struct Fast : TreeSolver {
  vector<Bundle> cache;
  GlobalAngles gs{};
  int level, limit = 4000000;
  I nb = 0, miss = 0, tries = 0, generated = 0, success = 0, hits = 0, vis = 0;

  I work = 0, budget = 0;
  D s(D x) const { return x.conj(); }
  D h(D x) const { return sh - x; }
  D r(D x) const { return sh - s(x); }
  D t(D x) const { return advance(x, 1); }
  D ti(D x) const { return advance(x, 3); }
  bool in(D x) const { return x.w > 2 * H || poly.p(x.rot(angle)) != 1; }
  bool either(D x) const { return in(x) || in(s(x)); }
  bool cover(D y, int d) {
    return f(ti(y), d, false, true) || f(ti(h(y)), d, false, true);
  }
  bool gap(D x, int d, bool known = false) {
    if (++work > budget)
      return true;
    if (!in(x) || !in(s(x)))
      return false;
    D y = x.rot(w1), z = x.rot(w2);
    if (!either(h(y)) || !either(h(z)) || (!known && !either(h(x))))
      return false;
    if (!d)
      return true;
    for (D a : {y, z}) {

      D b = h(a), c = s(b);
      if (in(b) && f(b, d - 1, true, false) && cover(a, d - 1))
        continue;
      if (in(c) && f(c, d - 1, true, false) && cover(s(a), d - 1))
        continue;
      if (!gap(b, d - 1, true) || !cover(a, d - 1) || !cover(s(a), d - 1))
        return false;
    }
    return true;
  }
  bool forward(D y, int d) {
    // Either y, h(y) both belong to D (and S y is covered)
    // or one is in D and the other is an uncovered F-point.
    D z = h(y);
    bool gy = gap(y, d, true);
    if (gy && f(z, d, true, false))
      return true;
    if (!gap(z, d, true))
      return false;
    if (f(y, d, true, false))
      return true;
    if (!gy)
      return false;
    // if y and its image under h are both in D, so are S y and h S y.
    return !d || cover(s(y), d - 1);
  }
  bool f(D x, int d, bool partner = false, bool already = false) {
    if (++work > budget)
      return true;
    if (!in(x) || !in(r(x)))
      return false;
    D y = t(x);
    if (!in(y) || !in(h(y)))
      return false;
    if (!d)
      return true;
    if (!partner && !f(r(x), d - 1, true) &&
        (!gap(h(x), d - 1, true) || !cover(x, d - 1)))
      return false;
    return already || forward(y, d - 1);
  }

  bool basic(Box b, int d) {
    auto checkv = [&](int i) { return f(unit(b.a + i * H, b.da), d); };
    return checkv(0) && checkv(8) &&
           (checkv(1) || (b.a + b.da >= H / 4 && checkv(7)));
  }
  bool go(Box b, int inv) {
    prepare(b, inv);
    budget = work + 1500;
    if (D{b.x, b.y, b.dx + b.dy}.beyond(2 * H) || !basic(b, 0))
      return true;
    I err = max({b.dc, b.dx * 2, b.dy * 2, b.da, b.db});
    if (err >= H / 2)
      return false;
    if (err <= H / 4 && !basic(b, 1))
      return true;
    if (err <= H / 32 && !basic(b, 2))
      return true;
    if (err <= H / 64 && !basic(b, 3))
      return true;
    gs.setup(b);
    for (int j = int(cache.size()) - 1; j >= 0; j--) {
      vis++;
      if (cache[j].test(gs, b)) {
        if (j < int(cache.size()) - 3)
          swap(cache[j], cache.back());
        hits++;
        return true;
      }
    }
    if (err > H / 8)
      return false;
    int L = 0;
    for (; L < 10 && err <= H >> (L + 1); L++)
      ;
    int maxn = L < 4 ? 0 : L < 5 ? 1 : L < 6 ? 2 : L < 7 ? 3 : 4;
    for (int k = 0; k <= maxn; k++) {
      int n0[] = {7, 11, 16, 27, 45};
      setmesh(n0[k]);
      double margin = min(
          .13, double(err) / H * ((k == 1 || k == 3) ? 1.35 : .52) + .23 / n);
      ++tries;
      setup({inv, double(b.c) / H, b.a * 40. / H, b.b * 40. / H,
             double(b.x) / H, double(b.y) / H},
            margin);
      if (propose(
              k > 2 ? 9 : 6,
              [&](Cert &c) {
                generated++;
                if (c.tree.size() > 70 && k < 3)
                  return false;
                Bundle z;
                z.init(*this, c);
                if (!z.test(gs, b))
                  return false;
                ++success;
                if (cache.size() >= 10) {
                  swap(cache[0], cache.back());
                  cache.pop_back();
                }
                cache.push_back(std::move(z));
                return true;
              },
              k < 2 ? 6 : 12))
        return true;
    }
    return false;
  }
  void split(Box b, int inv) {
    check(nb < limit);
    nb++;
    if (go(b, inv))
      return;
    I e = max({b.dc, 2 * b.dx, 2 * b.dy, b.da, b.db});
    if (e <= H >> level) {
      if (miss++ < 5)
        printf("miss %.5lf %.5lf %.5lf %.5lf %.5lf\n", b.c * .5 / H,
               b.a * 40. / H, b.b * 40. / H, b.x * 1. / H, b.y * 1. / H);
      return;
    }
    auto f = [&](I &v, I &r) {
      check(r > 0 && r % 2 == 0);
      r /= 2;
      v -= r;
      split(b, inv);
      v += 2 * r;
      split(b, inv);
    };
    if (e == b.da)
      f(b.a, b.da);
    else if (e == b.db)
      f(b.b, b.db);
    else if (e == b.dc)
      f(b.c, b.dc);
    else if (e == b.dx * 2)
      f(b.x, b.dx);
    else
      f(b.y, b.dy);
  }
};
int main(int argc, char **argv) {
  check(argc >= 4);
  int a = atoi(argv[1]), m = 8, l = atoi(argv[2]);
  check((a == 0 || a == 1) && l >= 4 && l <= 20);
  for (int j = 3; j < argc; j++) {
    int k = atoi(argv[j]);
    check(k >= 0 && k < 36);
    Fast s;
    s.level = l;
    s.split({H / 2, 0, 0, H / 4, (2 * k + 1) * H / (2 * m), H / 2, 2 * H, 2 * H,
             H / 4, H / (2 * m)},
            a);
    printf("a=%d k=%d L=%d nodes=%ld miss=%ld hits=%ld ok=%ld\n", a, k, l,
           long(s.nb), long(s.miss), long(s.hits), long(s.success));
    fflush(stdout);
  }
}
