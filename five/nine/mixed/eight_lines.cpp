// Four isolated lines for the 4+1 eight-mode family.
// pt=0,1,2 means rotation partner. pt=3,4,5,6 means reflection partner.
// bad() checks the two boundary moment equations derived in 八维核几何.md.
#include "../direct/balls.hpp"
#include <cstdio>
using namespace nine;
struct Test {
  Polygon P;
  D u[5], sh[5], o, b, axis;
  int k, g, pt;
  int aa[4];
  Test(int k_, int l, int p) : k(k_), g(l), pt(p) {
    aa[0] = -3;
    aa[1] = 3;
    aa[2] = 0;
    aa[3] = 1;
    for (int i = 0; i < 4; i++)
      u[i] = e(aa[i]);
    u[4] = e(-1);
    if (pt >= 3)
      axis = unit((aa[pt - 3] - 1) * k * H / 4);
  }
  D e(int j) { return unit(j * k * H / 2); }
  D m(D z, int f, int d) {
    return {z.x * f / d, z.y * f / d, (z.w * f + d - 1) / d + 2};
  }
  void setup(I h, I w, I s, I t) {
    D x = D{0, h, w};
    if (g == 1)
      x = x.rot(e(-1));
    sh[2] = x;
    if (g < 2) {
      sh[3] = m(x + x.rot(e(1)), 1, 2);
      sh[4] = m(x + x.rot(e(1)).conj(), 1, 2);
    } else {
      int j = g == 2 ? 3 : -3;
      sh[3] = x.rot(e(j)) - x.rot(e(1));
      sh[4] = x.rot(e(j)) + x.rot(e(-1));
    }
    if (pt < 3) {
      b = unit(s, t);
      if (pt == 0)
        o = {};
      else {
        int r = 1 - aa[pt - 1];
        D z;
        for (int i = 0; i < 8; i++)
          z = z + m(sh[3].rot(e(i * r)), 8 - i, 9);
        o = z;
      }
    } else {
      int j = pt - 3;
      D d = sh[4] - sh[j].conj().rot(e(aa[j] - 1));
      o = m(d, 1, 2) + D{s, 0, t}.rot(axis);
      b = axis;
    }
  }
  D turn(D v, int i) { return i == 4 ? v.conj() : v; }
  D map(D q, int i) { return turn(q, i).rot(u[i]) + sh[i]; }
  D inv(D p, int i) { return turn((p - sh[i]).rot(u[i].conj()), i); }
  int inside(D p) {
    D z = p - o;
    if (z.w >= 4 * H)
      return 3;
    if (abs(z.x) > 6 * H || abs(z.y) > 6 * H)
      return 1;
    return P.p(z.rot(b.conj()));
  }
  bool poss(I h, I w, I s, I t) {
    setup(h, w, s, t);
    if (o.beyond(5 * H / 4))
      return false;
    if (o.w >= 2 * H)
      return true;
    D c = sh[2] - sh[3] + sh[4].conj();
    auto bad = [&](int mode) {
      return mode == 1 ? abs(3 * o.y + c.y) > 3 * o.w + c.w
                       : abs(o.x + c.x) > o.w + c.w;
    };
    if (pt >= 3) {
      if (bad(pt == 5 ? -1 : 1))
        return false;
    } else {
      if ((bad(1) || bad(-1)) && ((s > t && H - s > t) || bad(1)) &&
          (abs(s - H / 2) > t || bad(-1)))
        return false;
    }
    if (pt >= 3) {
      int j = pt - 3;
      D diff = map(inv(o, j), 4) - o;
      if (diff.beyond(0))
        return false;
    }
    for (D v : P.V) {
      D p = o + v.rot(b);
      bool ok = false;
      for (int j = 0; j < 5 && !ok; j++) {
        D q = inv(p, j);
        if (q.beyond(5 * H / 4))
          continue;
        ok = true;
        for (int i = 0; i < 5; i++)
          if (i != j && inside(map(q, i)) == 1) {
            ok = false;
            break;
          }
      }
      if (!ok)
        return false;
    }
    return true;
  }
  I nb = 0, miss = 0;
  int maxdepth = 0;
  void visit(I h, I w, I s, I t, int d) {
    ++nb;
    maxdepth = std::max(maxdepth, 14 - d);
    if (!poss(h, w, s, t))
      return;
    if (d == 0) {
      ++miss;
      return;
    }
    for (int i : {-1, 1})
      for (int j : {-1, 1})
        visit(h + i * w / 2, w / 2, s + j * t / 2, t / 2, d - 1);
  }
  bool run() {
    visit(0, 4 * H, pt < 3 ? H / 2 : 0, pt < 3 ? H / 2 : 2 * H, 14);
    printf("k=%d line=%d pair=%d boxes=%ld depth=%d miss=%ld\n", k, g, pt,
           long(nb), maxdepth, long(miss));
    return !miss;
  }
};
int main() {
  bool ok = true;
  for (int k : {1, 5, 7})
    for (int j = 0; j < 4; j++)
      for (int m = 0; m < 7; m++)
        ok &= Test(k, j, m).run();
  return ok ? 0 : 1;
}
