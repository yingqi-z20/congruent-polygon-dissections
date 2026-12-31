// Heuristic only. Each retained tree has to be replayed in bank.hpp.
#include "gate.hpp"
#include "tree.hpp"
#include "mesh.hpp"
#include <iostream>
#include <string>
#include <tuple>
struct Found {
  I w;
  Seed h;
  vector<Tree::Obs> obs;
};
int main(int argc, char **argv) {
  ck(argc == 10);
  int n = atoi(argv[1]), beta = atoi(argv[2]), size = atoi(argv[8]),
      keep = atoi(argv[9]);
  Gate g(n, beta);
  Box b{};
  for (int i = 0; i < 5; i++)
    b.m[i] = llround(H * atof(argv[3 + i]));
  g.set(b);
  Tree t(g);
  t.setup();
  Mesh u(t);
  Tab tab(n, b.m[4]);
  vector<Found> list;
  int tried = 0;
  u.go(size, DEG, 0.85 / size, 1200, [&](Seed h, int) {
    ++tried;
    Cert c = t.check(tab, h, t.obs);
    if (!c.covers(b))
      return false;
    I lo = 0, hi = H / 8;
    while (lo + 1 < hi) {
      I r = (lo + hi) / 2;
      Box p = b;
      p.r = {r, r, r, r, r / 4};
      if (c.covers(p))
        lo = r;
      else
        hi = r;
    }
    if (lo > 0 && t.obs.size() <= 3000)
      list.push_back({lo, h, t.obs});
    return int(list.size()) >= max(64, 8 * keep);
  });
  stable_sort(list.begin(), list.end(),
              [](const Found &a, const Found &b) { return a.w > b.w; });
  vector<Seed> old;
  for (auto &s : list) {
    bool repeat = false;
    for (auto p : old)
      if (abs(p.frac - s.h.frac) + abs(p.len - s.h.len) < H / 70)
        repeat = true;
    if (repeat)
      continue;
    old.push_back(s.h);
    cout << n << " " << beta << " " << b.m[4] << " " << s.h.frac << " "
         << s.h.len << " " << s.obs.size();
    for (auto a : s.obs)
      cout << " " << a.w << " " << a.k << " " << a.p << " " << a.l;
    cout << "\n";
    if (int(old.size()) == keep)
      break;
  }
  cerr << tried << " " << old.size() << " "
       << (list.empty() ? 0 : list.front().w) << " "
       << double(clock()) / CLOCKS_PER_SEC << endl;
}
