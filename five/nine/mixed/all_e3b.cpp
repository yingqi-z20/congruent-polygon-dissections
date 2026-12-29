// E3b after the remaining reflection partner is made into conjugation.
#include "../direct/balls.hpp"
#include <cstdio>
using namespace nine;

struct Solver {
  Polygon P;
  D u[5];
  I seen = 0, miss = 0;
  int deepest = 0;
  static D turn(D z, int i) { return i == 2 || i == 4 ? z.conj() : z; }
  bool possible(I h, I w, I angle, I delta) {
    u[3] = unit(angle - 3 * H / 2, delta);
    u[4] = unit(-angle, delta);
    D c = {h, 0, w};
    check(h % 4 == 0 && w % 4 == 0);
    D t = D{5 * h / 4, 0, 5 * w / 4}.rot(unit(3 * H / 2));
    D shift[5] = {{}, {}, {}, t, t};
    auto fit = [&](D q) {
      for (int i = 0; i < 5; i++)
        if (P.p(turn(q, i).rot(u[i]) + shift[i] - c) == 1)
          return false;
      return true;
    };
    for (D v : P.V) {
      bool ok = false;
      for (int i = 0; i < 5; i++)
        if (fit(turn((v + c - shift[i]).rot(u[i].conj()), i))) {
          ok = true;
          break;
        }
      if (!ok)
        return false;
    }
    return true;
  }
  void visit(I h, I w, I a, I d, int depth) {
    ++seen;
    if (depth > deepest)
      deepest = depth;
    if (!possible(h, w, a, d))
      return;
    if (depth >= 18) {
      if (++miss <= 5)
        printf("miss h=%ld a=%ld\n", long(h), long(a));
      return;
    }
    for (int i : {-1, 1})
      for (int j : {-1, 1})
        visit(h + i * w / 2, w / 2, a + j * d / 2, d / 2, depth + 1);
  }
  bool run() {
    u[0] = u[2] = unit(0);
    u[1] = unit(-3 * H);
    for (int k = 0; k < 9; k++)
      visit(0, 2 * H, k * H + H / 2, H / 2, 0);
    printf("E3b all boxes=%ld depth=%d miss=%ld\n", long(seen), deepest,
           long(miss));
    return !miss;
  }
};
int main() { return Solver().run() ? 0 : 1; }
