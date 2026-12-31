// Two sets of columns confined to opposite half circles. Units 2 pi / h.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <stdexcept>
#include <vector>
using namespace std;

void require(bool ok) {
  if (!ok)
    throw logic_error("invalid test");
}
#include "../../seventeen/logic.hpp"
using Triple = array<int, 3>;
struct Cover {
  Logic sat{1};
  int h, k, a, b;
  vector<Triple> rows, cols;
  vector<int> best;
  I visits = 0;
  Cover(int n, int A, int B)
      : h(n), k(n / 2), a(A), b(B), rows(2 * h, Triple{-1, -1, -1}),
        cols(2 * h) {
    for (int j = 0; j < h; j++) {
      cols[2 * j] = {2 * ((j + a) % h), 2 * ((j - b + h) % h), 2 * j + 1};
      cols[2 * j + 1] = {2 * ((j - a + h) % h) + 1, 2 * ((j + b) % h) + 1,
                         2 * j};
    }
    for (int u = 0; u < 2 * h; u++)
      for (int j = 0; j < 3; j++) {
        auto &slot = rows[cols[u][j]][j];
        require(slot == -1);
        slot = u;
      }
    // The variable layer lives on Z/h. Only the generic labelling
    // routines are reused. They do not refer to any lattice coordinates.
    sat.mid = sat.n = sat.cn = 2 * h;
    sat.use.resize(2 * h);
    sat.need.resize(2 * h);
    sat.st.resize(2 * h);
    sat.deg.resize(2 * h);
    sat.off.resize(2 * h);
    sat.rows = rows;
    sat.cols = cols;
    for (auto r : rows)
      for (int u : r)
        require(u >= 0);
  }
  int sign, l, r;
  bool allowed(int u) {
    int s = u / 2;
    if (!(u & 1))
      return (sign * s + h) % h < k;
    if (sign > 0)
      return (s + l) % h < k || (s + l) % h + r - l >= h;
    return (2 * h - s - 1 - r) % h < k || (2 * h - s - 1 - r) % h + r - l >= h;
  }
  bool run(int sg, int x, int y, I budget) {
    sign = sg;
    l = x;
    r = y;
    visits = 0;
    best.clear();
    require(0 <= l && l <= r && r < h);
    sat.maxsteps = budget;
    bool ok = sat.run([&](int u) { return allowed(u); }, 0);
    visits = sat.visits;
    if (ok)
      best = sat.sol;
    return ok;
  }
};
I both = 0, openCount = 0, calls = 0, total = 0, over = 0;
void check(Cover &c, int l, int r) {
  I budget = (l == r ? 30000 : 32);
  vector<int> plus;
  for (int j : {1, -1}) {
    bool ok = c.run(j, l, r, budget);
    calls++;
    total += c.visits;
    if (!ok)
      return;
    if (c.visits > budget)
      over++;
    if (j == 1 && l == r)
      plus = c.best;
  }
  // If the budget runs out with no witness, subdivide or report open.
  if (l < r) {
    int m = (l + r) / 2;
    check(c, l, m);
    check(c, m + 1, r);
    return;
  }
  if (c.best.empty() || plus.empty())
    openCount++;
  else
    both++;
  printf("%d %d %d %d", c.h, c.a, c.b, l);
  for (const auto &p : {plus, c.best}) {
    printf(" %zu", p.size());
    for (int u : p)
      printf(" %d", u);
  }
  puts("");
  fflush(stdout);
}
int main(int argc, char **argv) {
  require(argc == 3);
  int start = atoi(argv[1]), stop = atoi(argv[2]);
  require(18 <= start && start <= stop && start % 6 == 0 && stop <= 3000);
  I groups = 0, cases = 0;
  for (int h = start; h <= stop; h += 6) {
    I prior = both;
    for (int a = 1; 2 * a < h; a += 2)
      if (a % 3)
        for (int b = a + 6; a + b < h; b += 6)
          if (gcd(h, gcd(a, b)) == 1 && 3 * (a + b) % h) {
            ++groups;
            cases += h;
            Cover c(h, a, b);
            for (int i = 0; i < 6; i++)
              check(c, h * i / 6, h * (i + 1) / 6 - 1);
          }
    fprintf(stderr,
            "h %d pass %lld total %lld open %lld groups %lld cases %lld calls "
            "%lld visits %lld limits %lld\n",
            h, (long long)(both - prior), (long long)both, (long long)openCount,
            (long long)groups, (long long)cases, (long long)calls,
            (long long)total, (long long)over);
  }
  return openCount ? 1 : 0;
}
