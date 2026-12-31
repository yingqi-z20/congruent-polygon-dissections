#include "poly.hpp"
#include <cstdlib>
#include <fstream>
#include <numeric>
#include <set>
#include <unordered_set>
struct Dir {
  L a, b, c, low, up, t;
};
struct Vox {
  int D;
  vector<Dir> dirs;
  set<array<L, 3>> seen;
  unordered_set<L> all;
  vector<W> p;
  // Optional set of parent boxes, with their ancestors.
  bool restrict_parent = false;
  unordered_set<L> allowed;
  static L key(L dim, L a, L b, L c) {
    return (((dim << 16) | a) << 16 | b) << 16 | c;
  }
  void allow(const char *path) {
    restrict_parent = true;
    ifstream file(path);
    assert(file);
    L a, b, c;
    while (file >> a) {
      file >> b >> c;
      assert(file && min({a, b, c}) >= 0 && max({a, b, c}) < D / 2);
      for (int dim = D / 2; dim > 0; dim /= 2) {
        allowed.insert(key(dim, a, b, c));
        a /= 2;
        b /= 2;
        c /= 2;
      }
    }
    assert(file.eof());
  }
  void add(W k) {
    k.w = 0;
    if (k == W{})
      return;
    k = k.reduce();
    if (k.x < 0 || (!k.x && (k.y < 0 || (!k.y && k.z < 0))))
      k = -k;
    if (!seen.insert({k.x, k.y, k.z}).second)
      return;
    auto [x, y, z, w] = k;
    L lo = 1ll << 60, hi = -lo;
    for (auto v : p) {
      L s = k.at(v) * D, d = v.w;
      lo = min(lo, (s - (s % d + d) % d) / d);
      hi = max(hi, (s + (-s % d + d) % d) / d);
    }
    dirs.push_back({x, y, z, lo, hi, abs(x) + abs(y) + abs(z)});
  }
  void check(L i, L j, L k, L t) {
    if (restrict_parent && t > 1 &&
        !allowed.count(key(D / t, i / (2 * t), j / (2 * t), k / (2 * t))))
      return;
    for (auto &d : dirs) {
      L q = i * d.a + j * d.b + k * d.c, r = t * d.t;
      if (q + r < d.low || q - r > d.up)
        return;
    }
    if (t == 1) {
      all.insert(((i / 2) * D + j / 2) * D + k / 2);
      return;
    }
    t /= 2;
    for (int a : {-1, 1})
      for (int b : {-1, 1})
        for (int c : {-1, 1})
          check(i + a * t, j + b * t, k + c * t, t);
  }
  void solve() {
    dirs.clear();
    seen.clear();
    vector<W> e = {{1, 0, 0}, {0, 1, 0}, {0, 0, 1}};
    for (auto v : e)
      add(v);
    for (int i = 0; i < int(p.size()); i++)
      for (int j = 0; j < i; j++) {
        W a = (p[i].mul(p[j].w) + p[j].mul(-p[i].w)).reduce();
        for (W v : e)
          add(a.cross(v));
        for (int l = 0; l < j; l++)
          add(a.cross(p[l].mul(p[j].w) + p[j].mul(-p[l].w)));
      }
    check(D, D, D, D);
  }
};
int main(int ac, char **av) {
  Vox v;
  int n;
  v.D = atoi(av[1]);
  int D = v.D;
  assert(D > 0 && D <= 65536 && !(D & (D - 1)));
  assert(ac == 2 || ac == 3);
  if (ac == 3)
    v.allow(av[2]);
  while (cin >> n) {
    v.p.resize(n);
    for (auto &p : v.p)
      cin >> p.x >> p.y >> p.z >> p.w;
    assert(cin);
    v.solve();
  }
  cerr << v.all.size() << "\n";
  vector<L> r(v.all.begin(), v.all.end());
  sort(r.begin(), r.end());
  for (L k : r)
    cout << k / D / D << " " << k / D % D << " " << k % D << "\n";
}
