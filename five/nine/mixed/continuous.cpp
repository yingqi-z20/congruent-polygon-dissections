// Centred cases B1 and B2. Floating point is used only to propose trees.
// Continuous angle in each slab. The only pruning methods are the
// translation bound, basic() and valid(). A skipped slab or a miss
// is a failure; no floating point filter is used for exclusion.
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
    unsigned flags, want;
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
    if (tr.flags & 1) {
      int v0 = poly.p(z);
      if (v0 != 1 + int(tr.want & 1))
        return -1;
      s.put(24, v0);
    }
    if (tr.flags & 2) {
      int v0 = poly.p(-z);
      if (v0 != 1 + int(tr.want >> 1))
        return -1;
      s.put(25, v0);
    }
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
  // A triangular mesh in one twelfth of the plane.  Its sole purpose is
  // to propose test trees.  Neither its accuracy nor any mesh deduction
  // enters an accepted certificate.
  struct Mesh {
    int n = 0, sz, L, mid;
    vector<V> pos;
    vector<int> table;
    static constexpr double rt3 = 1.7320508075688772;
    void init(int nn) {
      if (n == nn)
        return;
      n = nn;
      mid = n * 2 + 4;
      L = mid * 2 + 1;
      for (int y = 0; y <= n + 1; y++)
        for (int x = y; x <= n + 1; x++) {
          if (x * x + x * y + y * y > (n + 1) * (n + 1))
            break;
          pos.emplace_back(V(x + y * .5, y * (rt3 * .5)) / double(n));
        }
      sz = pos.size();
      table.assign(L * L, sz * 12);
      int idx = 0;
      for (int y = 0; y <= n + 1; y++)
        for (int x = y; x <= n + 1; x++) {
          if (x * x + x * y + y * y > (n + 1) * (n + 1))
            break;
          for (int s = 0; s < 2; s++) {
            int a = s ? x + y : x, b = s ? -y : y;
            for (int k = 0; k < 6; k++) {
              table[(a + mid) * L + b + mid] = idx * 12 + s * 6 + k;
              int aa = a + b;
              b = -a;
              a = aa;
            }
          }
          ++idx;
        }
    }
    int near(V z) const {
      double fy = z.imag() * (2 * n / rt3);
      double fx = z.real() * n - fy * .5;
      int x = int(fx + mid + .5), y = int(fy + mid + .5);
      if (x < 0 || y < 0 || x >= L || y >= L)
        return sz * 12;
      return table[x * L + y];
    }
  };
  Mesh meshes[32];
  Mesh *mesh;
  int sz;
  // Composition of the 12 actions R^s e^k.  These tables serve only the mesh.
  int action[24][12], back[24][12], compose[12][12];
  void tables() {
    for (int t0 = 0; t0 < 12; t0++)
      for (int j = 0; j < 24; j++) {
        int k = t0 % 6, s = t0 / 6;
        int a = (j / 6 ^ s) * 6 + ((s ? -1 : 1) * (j % 6) + k + 6) % 6;
        action[j][t0] = a;
        back[a][t0] = j;
        if (j < 12)
          compose[j][t0] = a;
      }
  }
  V pos(int k) { return mesh->pos[k]; }
  static D approx(V w) {
    return {I(round(w.real() * H)), I(round(w.imag() * H)), 0};
  }
  Set receive(int k, int d) const {
    Set o = grid[k].base;
    if (d)
      for (int j = 0; j < 24; j++) {
        int b = grid[k].nb[j];
        int v = hist[d - 1][b / 12].get(back[flip(j)][b % 12]);
        if (!v)
          return {~0u, ~0u};
        o.put(j, v);
      }
    return o;
  }
  bool extract(int k, int d, int var, int req, Tree &tree, int g = 0) {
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

    unsigned child = 0;
    while (b) {
      int j = __builtin_ctz(b);
      b &= b - 1;
      child |= 1u << action[j][g];
    }
    b = child;
    while (b) {
      int i = 31 - __builtin_clz(b);
      b -= 1u << i;
      int j = back[i][g];
      int to = grid[k].nb[j];
      if (d <= 0 || !extract(to / 12, d - 1, back[flip(j)][to % 12], h.get(j),
                             tree, compose[to % 12][g]))
        return false;
    }
    unsigned flags = bits >> 24;
    if (g % 2)
      flags = ((flags & 1u) << 1) | (flags >> 1);
    unsigned want = h.yes >> 24;
    if (g % 2)
      want = ((want & 1u) << 1) | (want >> 1);
    tree.push_back({child, flags, want});
    return true;
  }
  long long grids = 0, rejected = 0;
  bool search(int n, int maxd, I err) {
    grids++;
    if (grids == 1)
      tables();
    mesh = meshes;
    while (mesh->n && mesh->n != n) {
      mesh++;
      check(mesh < meshes + 32);
    }
    mesh->init(n);
    sz = mesh->sz;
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
          j = sz * 12;
        continue;
      }
      V w = pos(k);
      D z = approx(w);
      z.w = err;
      p.base.put(24, poly.p(z));
      p.base.put(25, poly.p(-z));
      V a = w * U[0], b = w * U[1];
      for (int j = 0; j < 12; j++) {
        p.nb[j] = mesh->near((j < 6 ? a : b) + delta[j]);
        p.nb[j + 12] = mesh->near((w - delta[j]) * U[1 - j / 6]);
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
          if (k == sz || nbad > 12)
            continue;
          Cert C;
          C.seed = approx(pos(k));
          if (extract(k, d, -1, 0, C.tree) && checkcert(C)) {
            if (cache.size() >= 64)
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

  I stats[20] = {}, nb = 0, miss = 0;
  static constexpr int limit = 16;
  bool attempt(I x, I y, I w, I a, I da) {
    I err = max(w, da);
    if (D{x, y, 2 * w}.beyond(2 * H)) {
      stats[0]++;
      return true;
    }
    setup(0, x, y, 0, w, 0);
    u[0] = unit(a, da);
    u[1] = u[0].conj();
    for (int d = 1; d <= (err >= H / 128 ? 2 : 1); d++)
      for (int i = 0; i < 3; i++)
        if (!basic(poly.V[i], d, -1, 0, true)) {
          stats[d]++;
          return true;
        }
    for (int j = int(cache.size()) - 1; j >= max(0, int(cache.size()) - 64);
         j--) {
      if (checkcert(cache[j])) {
        if (j < int(cache.size()) - 6)
          swap(cache[j], cache.back());
        hits++;
        return true;
      }
    }
    if (err < H / 128)
      for (int i = 0; i < 3; i++)
        if (!basic(poly.V[i], 2, -1, 0, true)) {
          stats[2]++;
          return true;
        }
    if (err > H / 64)
      return false;
    int k = 0;
    for (int v = 64; v < 2048 && err < H / v; v *= 2)
      k++;
    int n[] = {12, 19, 29, 48, 78, 126};
    int m[] = {5, 7, 8, 9, 11, 13};
    I b[] = {65, 100, 160, 270, 420, 720};
    for (int j = max(0, k - 2); j <= k; j++) {
      if (search(n[j], m[j], err * (j == 0 ? 5 : j == 1 ? 6 : 7) + H / b[j])) {
        stats[3 + j]++;
        return true;
      }
    }
    if (err <= H / 2048) {
      for (int v : {48, 65, 93, 135, 190, 270}) {
        if (err >= H / 8192 && v > 100)
          break;
        for (int j : {2, 0, 3, 1, 4})
          if (search(v, 13, H * j / (2 * v) + err * 7)) {
            stats[9]++;
            return true;
          }
      }
    }
    return false;
  }
  void visit(I x, I y, I w, I a, I da) {
    ++nb;
    if ((nb % 200000) == 0) {
      fprintf(stderr, "boxes=%lld\n", (long long)nb);
      fflush(stderr);
    }
    if (miss >= 8)
      return;
    if (attempt(x, y, w, a, da))
      return;
    if (max(w, da) <= H / (1 << limit)) {
      if (miss++ < 6)
        printf("MISS(%.8lf,%.8lf;%.9lf) rad=%ld da=%ld\n", double(x) / H,
               double(y) / H, double(a) * 40 / H, long(w), long(da));
      return;
    }
    if (da > w) {
      for (int j : {-1, 1})
        visit(x, y, w, a + da / 2 * j, da / 2);
    } else {
      for (int i : {-1, 1})
        for (int j : {-1, 1})
          visit(x + i * w / 2, y + j * w / 2, w / 2, a, da);
    }
  }
  bool run(I a, I da) {
    visit(0, 0, 2 * H, a, da);
    printf("ty=%d al=%d a=%ld da=%ld boxes=%ld misses=%ld cnt=", type, alpha,
           long(a), long(da), long(nb), long(miss));
    for (int j = 0; j < 10; j++)
      printf("%ld,", long(stats[j]));
    printf(" hits=%lld grids=%lld rejected=%lld\n", hits, grids, rejected);
    fflush(stdout);
    return miss == 0;
  }
};

int main(int argc, char **argv) {

  if (argc != 3)
    return 2;
  int ty = atoi(argv[1]);
  int i = atoi(argv[2]);
  if (ty < 0 || ty > 2 || i < 0 || i >= (ty == 2 ? 144 : 72))
    return 2;
  return !Centred(ty == 2 ? 2 : 1, ty == 1).run((2 * i + 1) * H / 64, H / 64);
}
