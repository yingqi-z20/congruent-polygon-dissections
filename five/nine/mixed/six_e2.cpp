// Exception E2. Scale the angular parameter so that one unit is 40 degrees.
#include "../direct/balls.hpp"
#include <cstdio>
using namespace nine;

struct Solver {
  Polygon P;
  D a;
  I seen = 0, miss = 0;
  int deepest = 0;
  bool possible(I h, I w, I s, I t) const {
    // P is rotated through s+-t. Undo this rotation when testing membership.
    D d = {h, 0, w}, b = unit(s, t);
    auto inside = [&](D z) { return P.p(z.rot(b.conj())) != 1; };
    auto fit = [&](D q) {
      D z = (q + d).rot(a);
      return inside(-q) && inside(q.conj() + d + d) && inside(d + z) &&
             inside(d - z);
    };
    for (int j = 0; j < 9; j++) {
      D v = unit(s + j * H, t);
      if (fit(unit(s + j * H + 3 * H / 2, t)) ||
          fit(unit(s + j * H - 3 * H / 2, t)))
        continue;
      if (fit((v - d - d).conj()))
        continue;
      D z = (v - d).rot(a.conj());
      if (!fit(z - d) && !fit(-z - d))
        return false;
    }
    return true;
  }
  void visit(I h, I w, I s, I t, int depth) {
    ++seen;
    if (depth > deepest)
      deepest = depth;
    if (!possible(h, w, s, t))
      return;
    if (depth >= 16) {
      if (++miss <= 5)
        printf("unresolved h=%ld w=%ld s=%ld t=%ld\n", long(h), long(w),
               long(s), long(t));
      return;
    }
    for (int i : {-1, 1})
      for (int j : {-1, 1})
        visit(h + i * w / 2, w / 2, s + j * t / 2, t / 2, depth + 1);
  }
  bool run(int k) {
    a = unit(k * H);
    visit(H / 2, H / 2, H / 2, H / 2, 0);
    printf("E2 k=%d boxes=%ld depth=%d miss=%ld\n", k, long(seen), deepest,
           long(miss));
    return !miss;
  }
};
int main() {
  bool all = true;
  for (int k : {1, 2, 4})
    all &= Solver().run(k);
  return all ? 0 : 1;
}
