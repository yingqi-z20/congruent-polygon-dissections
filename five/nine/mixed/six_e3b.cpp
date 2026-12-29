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
  bool possible(I h, I w) const {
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
  void visit(I h, I w, int depth) {
    ++seen;
    if (depth > deepest)
      deepest = depth;
    if (!possible(h, w))
      return;
    if (depth >= 18) {
      if (++miss <= 5)
        printf("unresolved h=%ld w=%ld\n", long(h), long(w));
      return;
    }
    for (int i : {-1, 1})
      visit(h + i * w / 2, w / 2, depth + 1);
  }
  bool run(int k, bool eight) {
    I angle = k * H / (eight ? 2 : 1);
    u[0] = u[2] = unit(0);
    u[1] = unit(-3 * H);
    u[3] = unit(angle - 3 * H / 2);
    u[4] = unit(-angle);
    visit(0, 2 * H, 0);
    printf("E3b k=%d boxes=%ld depth=%d miss=%ld\n", k, long(seen), deepest,
           long(miss));
    return !miss;
  }
};
#include <string>
int main(int argc, char **argv) {
  bool eight = argc > 1 && std::string(argv[1]) == "eight";
  int angles[2][6] = {{1, 2, 4, 5, 7, 8}, {1, 5, 7, 11, 13, 17}};
  bool all = true;
  for (int k : angles[eight])
    all &= Solver().run(k, eight);
  return all ? 0 : 1;
}
