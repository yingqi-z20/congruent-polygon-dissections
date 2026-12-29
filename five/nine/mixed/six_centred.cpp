// Centred cases B1 and B2. Floating point is used only to propose trees.
#include "six_local.hpp"
struct Centred : Auto {
  Centred(int ty, int be) : Auto(ty, be) {}
  struct Set {
    unsigned yes = 0, no = 0;
    void put(int i, int v) {
      if (v == 2)
        yes |= 1u << i;
      if (v == 1)
        no |= 1u << i;
    }
    bool bad() const { return yes & no; }
    void del(int i) {
      yes &= ~(1u << i);
      no &= ~(1u << i);
    }
    int get(int i) const {
      return int(!(yes >> i & 1)) + 2 * int(!(no >> i & 1));
    }
  };
  static constexpr unsigned mask = 4095;
  Set reduce(Set z) const {
    if (z.bad())
      return {~0u, ~0u};
    unsigned v = all;
    for (int g = 0; g < 2; g++)
      if ((z.yes | z.no) >> (24 + g) & 1)
        v &= M[g][z.yes >> (24 + g) & 1];
    unsigned b = (z.yes | z.no) & mask;
    while (b) {
      int i = __builtin_ctz(b);
      b &= b - 1;
      v &= z.yes >> i & 1 ? q[i] : ~q[i];
    }
    for (int g = 0; g < 6; g++) {
      int i = 12 + A[g], j = 12 + B[g];
      int y = (z.yes >> i & 1) + (z.yes >> j & 1);
      int n = (z.no >> i & 1) + (z.no >> j & 1);
      if (y > 1)
        return {~0u, ~0u};
      if (y)
        v &= Z[g];
      else if (n == 2)
        v &= ~Z[g];
    }
    if (!v)
      return {~0u, ~0u};
    z.yes &= mask << 12;
    z.no &= mask << 12;
    for (int i = 0; i < 12; i++) {
      if (!(v & q[i]))
        z.no |= 1u << i;
      if (!(v & ~q[i]))
        z.yes |= 1u << i;
    }
    for (int g = 0; g < 6; g++) {
      int i = 12 + A[g], j = 12 + B[g];
      unsigned h = 1u << i, k = 1u << j;
      if (!(v & Z[g]))
        z.no |= h | k;
      if (z.yes & h)
        z.no |= k;
      if (z.yes & k)
        z.no |= h;
      if (!(v & ~Z[g])) {
        if (z.no & h)
          z.yes |= k;
        if (z.no & k)
          z.yes |= h;
      }
    }
    return z;
  }
  int flip(int j) const { return (j + 12) % 24; }
  D next(D z, int j) const {
    int i = j % 12, s = i / 6;
    return j < 12 ? z.rot(u[s]) + t[i] : (z - t[i]).rot(u[s ^ 1]);
  }
  // proof format: postorder traversal of a subtree in which every node
  // has a set of labelled children and optionally direct P facts.
  struct Rec {
    unsigned children;
    unsigned flags;
  };
  using Tree = vector<Rec>;
  struct Cert {
    D seed;
    Tree tree;
  };
  vector<Cert> cache;
  long long hits = 0;
  int valid(const Tree &tree, int &idx, D z, int var) {
    if (z.w >= 3 * H || idx < 0)
      return -1;
    if (std::abs(z.x) > 16 * H || std::abs(z.y) > 16 * H)
      return -1;
    auto tr = tree[idx--];
    Set s;
    if (tr.flags & 1)
      s.put(24, poly.p(z));
    if (tr.flags & 2)
      s.put(25, poly.p(-z));
    unsigned b = tr.children;
    while (b) {
      int j = __builtin_ctz(b);
      b &= b - 1;
      int a = valid(tree, idx, next(z, j), flip(j));
      if (a < 0)
        return -1;
      if (!a)
        return 0;
      s.put(j, a);
    }
    Set v = reduce(s);
    if (v.bad())
      return 0;
    if (var < 0)
      return 3;
    return v.get(var);
  }
  bool checkcert(const Cert &C) {
    int i = C.tree.size() - 1;
    return valid(C.tree, i, C.seed, -1) == 0;
  }
  using V = complex<double>;
  struct Point {
    Set base;
    int nb[24];
  };
  vector<Point> grid;
  vector<vector<Set>> hist;
  V delta[12], U[2];
  int N, L, sz;
  V pos(int i) const {
    return V((i % L - N - .123) / N, (i / L - N - .362) / N);
  }
  int near(V w) {
    int x = round(w.real() * N + .123) + N, y = round(w.imag() * N + .362) + N;
    if (x < 0 || y < 0 || x >= L || y >= L)
      return sz;
    return y * L + x;
  }
  static D approx(V w) {
    return {I(round(w.real() * H)), I(round(w.imag() * H)), 0};
  }
  Set receive(int k, int d) const {
    Set o = grid[k].base;
    if (d)
      for (int j = 0; j < 24; j++) {
        int b = grid[k].nb[j];
        int v = hist[d - 1][b].get(flip(j));
        if (!v)
          return {~0u, ~0u};
        o.put(j, v);
      }
    return o;
  }
  bool extract(int k, int d, int var, int req, Tree &tree) {
    if (tree.size() > 2048)
      return false;
    Set h = receive(k, d);
    auto need = [&](Set z) {
      Set v = reduce(z);
      return v.bad() || (var >= 0 && v.get(var) == req);
    };
    if (!need(h))
      return false;
    unsigned b = (h.yes | h.no) & ((1u << 24) - 1);
    while (b) {
      int i = __builtin_ctz(b);
      b &= b - 1;
      Set z = h;
      z.del(i);
      if (need(z))
        h = z;
    }
    for (int i : {24, 25}) {
      Set z = h;
      z.del(i);
      if (need(z))
        h = z;
    }
    unsigned bits = (h.yes | h.no);
    b = bits & ((1u << 24) - 1);
    unsigned child = b;
    while (b) {
      int i = 31 - __builtin_clz(b);
      b -= 1u << i;
      if (d <= 0 || !extract(grid[k].nb[i], d - 1, flip(i), h.get(i), tree))
        return false;
    }
    tree.push_back({child, bits >> 24});
    return true;
  }
  long long grids = 0, rejected = 0;
  bool search(int n, int maxd, I err) {
    grids++;
    N = n;
    L = 2 * n + 2;
    sz = L * L;
    grid.resize(sz + 1);
    hist.resize(maxd + 1);
    for (auto &v : hist)
      v.resize(sz + 1);
    for (int j = 0; j < 2; j++)
      U[j] = V(u[j].x, u[j].y) / double(H);
    for (int j = 0; j < 12; j++)
      delta[j] = V(t[j].x, t[j].y) / double(H);
    for (int k = 0; k <= sz; k++) {
      Point &p = grid[k];
      p.base = {};
      if (k == sz) {
        p.base.no = 3u << 24;
        for (int &j : p.nb)
          j = sz;
        continue;
      }
      V w = pos(k);
      D z = approx(w);
      z.w = err;
      p.base.put(24, poly.p(z));
      p.base.put(25, poly.p(-z));
      V a = w * U[0], b = w * U[1];
      for (int j = 0; j < 12; j++) {
        p.nb[j] = near((j < 6 ? a : b) + delta[j]);
        p.nb[j + 12] = near((w - delta[j]) * U[1 - j / 6]);
      }
    }
    for (int d = 0; d <= maxd; d++) {
      int nbad = 0;
      bool change = false;
      for (int k = 0; k <= sz; k++) {
        Set sub = reduce(receive(k, d));
        hist[d][k] = sub;
        if (d)
          change |=
              sub.yes != hist[d - 1][k].yes || sub.no != hist[d - 1][k].no;
        if (sub.bad()) {
          ++nbad;
          if (k == sz || nbad > 50)
            continue;
          Cert C;
          C.seed = approx(pos(k));
          if (extract(k, d, -1, 0, C.tree) && checkcert(C)) {
            if (cache.size() >= 256)
              cache.erase(cache.begin());
            cache.push_back(std::move(C));
            return true;
          } else
            rejected++;
        }
      }
      if (nbad || (!change && d))
        return false;
    }
    return false;
  }

  bool basic(D z, int d, int from = -1, int req = 0, bool root = false) {
    if (z.w >= 3 * H)
      return true;
    if (from >= 0 && (abs(z.x) > 8 * H || abs(z.y) > 8 * H))
      return !req;
    if (!d && from >= 0 && !req)
      return true;
    Set s;
    s.put(24, root ? 2 : poly.p(z));
    s.put(25, poly.p(-z));
    if (from >= 0)
      s.put(from, req + 1);
    Set a = reduce(s);
    if (a.bad())
      return false;
    if (!d || (!req && s.get(24) == 1 && s.get(25) == 1))
      return true;
    for (int j = 0; j < 24; j++)
      if (j != from) {
        D p = next(z, j);
        if (!basic(p, d - 1, flip(j), 1))
          s.put(j, 1);
      }
    return !reduce(s).bad();
  }
  int arg;
  static constexpr int depth = 13;
  I stats[20] = {}, nb = 0, miss = 0;
  bool attempt(I x, I y, I w) {
    setup(0, x, y, 0, w, arg);
    if (D{x, y, 2 * w}.beyond(2 * H)) {
      stats[0]++;
      return true;
    }
    for (int d = 1; d <= 2; d++)
      for (int i = 0; i < 3; i++)
        if (!basic(poly.V[i], d, -1, 0, true)) {
          stats[d]++;
          return true;
        }
    for (int j = int(cache.size()) - 1; j >= 0; j--)
      if (checkcert(cache[j])) {
        if (j < int(cache.size()) - 6)
          swap(cache[j], cache.back());
        hits++;
        return true;
      }
    if (w > H / 64)
      return false;
    if (search(14, 5, w * 4 + H / 80)) {
      stats[3]++;
      return true;
    }
    if (w > H / 128)
      return false;
    if (search(27, 6, w * 5 + H / 160)) {
      stats[4]++;
      return true;
    }
    if (w > H / 256)
      return false;
    if (search(48, 7, w * 6 + H / 300)) {
      stats[5]++;
      return true;
    }
    if (w > H / 512)
      return false;
    if (search(83, 9, w * 6 + H / 400)) {
      stats[6]++;
      return true;
    }
    if (w > H / 1024)
      return false;
    if (search(150, 10, w * 6 + H / 700)) {
      stats[7]++;
      return true;
    }
    if (w <= H / 2048 && search(220, 13, w * 6 + H / 1100)) {
      stats[8]++;
      return true;
    }
    return false;
  }
  void visit(I x, I y, I w) {
    ++nb;
    if (attempt(x, y, w))
      return;
    if (w <= H / (I(1) << depth)) {
      if (miss++ < 8)
        printf("miss %.8f %.8f %.8f\n", double(x) / H, double(y) / H,
               double(w) / H);
      return;
    }
    for (int i : {-1, 1})
      for (int j : {-1, 1})
        visit(x + w / 2 * i, y + w / 2 * j, w / 2);
  }
  bool run(int a) {
    arg = a;
    visit(0, 0, 2 * H);
    printf("B%d alpha=%d angle=%d boxes=%ld miss=%ld counts=", type, alpha, arg,
           long(nb), long(miss));
    for (int j = 0; j < 9; j++)
      printf("%ld,", long(stats[j]));
    printf(" hits=%lld grids=%lld rejected=%lld\n", hits, grids, rejected);
    fflush(stdout);
    return !miss;
  }
};
#include <string>
int main(int argc, char **argv) {
  bool eight = argc > 1 && std::string(argv[1]) == "eight";
  int j = eight ? 2 : 1;
  int angles[12] = {2, 4, 8, 2, 4, 8, 1, 5, 7, 2, 4, 8};
  int n = 0;
  bool ok = true;
  for (int i = (eight ? 9 : 0); i < (eight ? 12 : 9); i++) {
    if (argc > j && atoi(argv[j]) != i % 9)
      continue;
    ok &= Centred(i < 6 ? 1 : 2, i / 3 == 1 ? 1 : 0).run(angles[i]);
    ++n;
  }
  return ok && n ? 0 : 1;
}
