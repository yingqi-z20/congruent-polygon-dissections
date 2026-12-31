#include "audit.hpp"
#include "corners.hpp"
#include "poly.hpp"
struct Search : Engine {
  vector<W> split;
  vector<int> mode;
  int rad;
  Search(int r, Fold f = {0, 0, 0})
      : Engine(r, f), split(cn), mode(cn), rad(r) {
    maxsteps = 10000;
  }
  int pick(const Region &c, W &a) {
    for (int i = 0; i < cn; ++i) {
      auto [x, y] = xy[i / 2];
      mode[i] = c.state({x, -y, i % 2}, split[i]);
    }
    int best = cn;
    bool lim = false;
    for (int sign : {1, 2}) {
      bool ok = run([&](int u) { return mode[u] == 4 || (mode[u] & sign); }, 0);
      if (!ok)
        return -1;
      if (visits > maxsteps)
        lim = true;
      else
        for (int u : sol)
          if (mode[u] == 4)
            best = min(best, u);
    }
    if (best == cn && lim) {
      for (int i = 0; i < cn; ++i)
        if (mode[i] == 4) {
          best = i;
          break;
        }
      if (best == cn)
        return 2;
    }
    if (best == cn)
      return 0;
    a = split[best];
    return 1;
  }
};
vector<Search> solver;
long long visited = 0, leaves = 0, lim = 0;
bool fold_faces = false;
int extra;
vector<W> target;
void go(const Region &c, vector<Search> &solver, int level = 0, int dim = 3,
        W plane = {}) {
  if (!target.empty()) {
    for (auto u : target)
      if (all_of(c.p.begin(), c.p.end(), [&](W v) { return u.at(v) < 0; }))
        return;
  }
  if (++visited % 100000 == 0)
    cerr << visited << " " << leaves << " " << lim << "\n";
  W a;
  for (; level < int(solver.size()); level++) {
    int q = solver[level].pick(c, a);
    if (q == -1)
      return;
    if (q == 1) {
      for (W u : {a, -a}) {
        auto t = c.cut(u);
        validate(t, c, u, plane);
        go(t, solver, level, dim, plane);
      }
      if (!a.z && dim == 3 && (a.x + a.y) % (a.w % 2 ? 3 : 6) == 0) {
        auto t = c.cut(a, true);
        validate(t, c, a, a);
        if (!fold_faces) {
          go(t, solver, level, dim - 1, a);
          return;
        }
        int i = a.x, j = -a.y;
        if (a.w % 2)
          i *= 2, j *= 2;
        if (i < 0 || (!i && j < 0))
          i *= -1, j *= -1;
        vector<Search> reduced;
        for (int v = 1; v <= extra; v++)
          reduced.emplace_back(v, Local::Fold{i, j, 0});
        go(t, reduced, 0, dim - 1, a);
      }
      return;
    }
    if (q == 2 && level + 1 == int(solver.size()))
      lim++;
  }
  for (auto a : {W{3, 3, 0, -2}, W{3, 3, 0, -4}, W{-3, 3, 0, -2},
                 W{-3, 3, 0, -4}, W{-1, 1, 0, -1}})
    if (all_of(c.p.begin(), c.p.end(), [&](W v) { return !a.at(v); }))
      return;
  leaves++;
  c.dump(cout);
}
int main(int ac, char **av) {
  ck(ac == 2 || ac == 3);
  int r = atoi(av[1]);
  ck(r > 0 && r <= 25);
  extra = r;
  string mode = ac == 2 ? "plain" : av[2];
  ck(mode == "plain" || mode == "fold" || mode == "wedge" || mode == "high" ||
     mode == "low");
  fold_faces = mode != "plain";
  if (mode == "high")
    target = {W{8, 0, 0, -7}};
  if (mode == "low")
    target = {W{-16, 0, 0, 1}};
  if (mode == "wedge")
    target = {W{64, 0, 0, -6}, W{-64, 0, 0, 10}, W{0, -32, 0, 26},
              W{0, 0, 32, -54}};
  for (int v = 1; v <= r; ++v)
    solver.emplace_back(v);
  Region a;
  a.init();
  go(a, solver);
  cerr << "nodes " << visited << " leaves " << leaves << " limits " << lim
       << "\n";
}
