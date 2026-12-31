// Exact cross-check of 半圈三分差.md. Compare with check_diff3.py.
#include "../../seventeen/logic.hpp"
#include <iostream>
#include <set>

constexpr int R = 9;
struct Fraction {
  int a, b;
  bool operator<(const Fraction &t) const { return a * t.b < t.a * b; }
};

int positive_mod(int x, int m) { return (x % m + m) % m; }

struct Window : Logic {
  Window(int d) : Logic(d) { maxsteps = 500000; }
  bool feasible(int e, int x, int y, int h, int sign) {
    return run(
        [&](int v) {
          auto [i, j] = xy[v / 2];
          int pos = (i - j) * x - 2 * e * j * h + (v % 2) * y;
          return positive_mod(sign * pos, 6 * h) < 3 * h;
        },
        0);
  }
};

int main() {
  vector<Window> rows;
  for (int j = 1; j <= R; j++)
    rows.emplace_back(j);
  for (int e : {1, 2}) {
    set<Fraction> cuts;
    for (int j = 1; j <= 4 * (R + 1); j++)
      for (int i = 0; i <= j * (3 - e); ++i)
        cuts.insert({i, j});
    vector<Fraction> c(cuts.begin(), cuts.end());
    array<int, R> last{};
    int cnt = 0, limit = 0;
    for (int i = 1; i < int(c.size()); ++i) {
      auto [a, b] = c[i - 1];
      auto [p, q] = c[i];
      // Arithmetic midpoint for x. Multiply by 2 to keep y integral too.
      int x = 2 * (a * q + p * b), h = 4 * b * q;
      set<int> u{0, 6 * h};
      for (int j = 0; j < rows.back().cn; j += 2) {
        auto [r, t] = rows.back().xy[j / 2];
        int base = -(r - t) * x + 2 * e * t * h;
        u.insert(positive_mod(base, 6 * h));
        u.insert(positive_mod(base + 3 * h, 6 * h));
      }
      int prev = 0, need = 0;
      for (int t : u) {
        if (!t)
          continue;
        int y = (prev + t) / 2;
        ck(prev < y && y < t);
        prev = t;
        bool rejected = false;
        for (int k = 0; k < R && !rejected; k++) {
          for (int sign : {-1, 1}) {
            auto &w = rows[k];
            bool ok = w.feasible(e, x, y, h, sign);
            if (w.visits > w.maxsteps)
              limit++;
            if (!ok) {
              rejected = true;
              need = max(need, k + 1);
              break;
            }
          }
        }
        ck(rejected);
        cnt++;
      }
      ck(need > 0);
      last[need - 1]++;
    }
    cout << e << " open x-intervals " << c.size() - 1 << " last radii";
    for (int v : last)
      cout << " " << v;
    cout << "\ny-intervals " << cnt << " limits " << limit << "\n";
    ck(!limit);
  }
}
