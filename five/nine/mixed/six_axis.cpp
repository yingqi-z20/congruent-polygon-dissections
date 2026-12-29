// Case A: real centre c, complex translation t.
#include "six_local.hpp"
struct Axis : Auto {
  Axis(int be) : Auto(0, be) {}
  struct Node {
    D z;
    unsigned mask;
    int p[6];
  };
  long long nodes = 0;
  void init(Node &h, bool root) {
    unsigned v = all;
    nodes++;
    {
      for (int j = 0; j < 6; j++) {
        h.p[j] = root && j == 0 ? 2 : poly.p(h.z.rot(r[j]) + shift);
        if (h.p[j] == 1)
          v &= ~Y[j];
      }
    }
    h.mask = v;
  }
  // try fixed additional gap/outgoing. Return not proven impossible
  bool fit(D z, int d, int from = -1, int req = 0, bool root = false) {
    if (z.w >= 4 * H)
      return true;
    if (from >= 0 && (std::abs(z.x) > 8 * H || std::abs(z.y) > 8 * H))
      return !req;
    if (!d && from >= 12 && !req)
      return true;
    Node h;
    h.z = z;
    init(h, root);
    unsigned v = h.mask;
    if (from >= 0 && from < 12)
      v &= req ? q[from] : ~q[from];
    if (from >= 12 && req) {
      int k = id[from - 12];
      if (h.p[k] == 1)
        return false;
      v &= Z[k];
    }
    if (!v || !d)
      return v;
    int memo[24][2] = {};
    auto check = [&](int j, int val) {
      if (j == from)
        return val == req;
      int &f = memo[j][val];
      if (f)
        return f > 0;
      int i = j % 12, s = i / 6;
      D a = j < 12 ? z.rot(u[s]) + t[i] : (z - t[i]).rot(u[s ^ 1]);
      f = fit(a, d - 1, (j + 12) % 24, val) ? 1 : -1;
      return f > 0;
    };
    while (v) {
      unsigned w = v & -v;
      bool upd = false;
      for (int i = 0; i < 12; i++)
        if (q[i] & w) {
          if (!check(i, 1)) {
            v &= ~q[i];
            upd = true;
            break;
          }
        }
      if (upd)
        continue;
      for (int j = 0; j < 6; j++)
        if (Z[j] & w && h.p[j] == 2) {
          int k = A[j] + 12, l = B[j] + 12;
          if (!((check(k, 1) && check(l, 0)) || (check(l, 1) && check(k, 0)))) {
            v &= ~Z[j];
            upd = true;
            break;
          }
        }
      if (upd)
        continue;
      for (int i = 0; i < 12; i++)
        if (!(q[i] & w) && !check(i, 0)) {
          v &= q[i];
          upd = true;
          break;
        }
      if (upd)
        continue;
      for (int j = 0; j < 6; j++) {
        if (Z[j] & w && h.p[j] == 2)
          continue;
        int k = A[j] + 12, l = B[j] + 12;
        if (check(k, 0) && check(l, 0))
          continue;
        if (!(Z[j] & w)) {
          v &= Z[j];
          upd = true;
          break;
        }
        if (h.p[j] == 1 ||
            !((check(k, 1) && check(l, 0)) || (check(l, 1) && check(k, 0)))) {
          v &= ~Z[j];
          upd = true;
          break;
        }
      }
      if (!upd)
        return true;
    }
    return false;
  }

  int arg;
  bool eight;
  I stats[5] = {}, nb = 0, miss = 0;
  int recent = -1;
  bool solve(int d) {
    if (recent >= 0 && !fit(poly.V[recent] - shift, d, -1, 0, true))
      return true;
    for (int i = 0; i < 9; i++) {
      if (!fit(poly.V[i] - shift, d, -1, 0, true)) {
        recent = i;
        return true;
      }
    }
    return false;
  }
  bool mid() {
    for (int n = 2; n <= 8; n *= 2)
      for (int i = 1; i < n; i += 2)
        for (int j = 0; j < 9; j++)
          if (!fit(poly.edge(j, i, n) - shift, 4, -1, 0, true))
            return true;
    return false;
  }
  void visit(I c, I x, I y, I wc, I w) {
    ++nb;
    if (abs(c) > wc + 5 * H / 4 || abs(x) > w + 4 * H || abs(y) > w + 4 * H ||
        abs(c) + wc <= H * 3 / 50) {
      stats[0]++;
      return;
    }
    setup(c, x, y, wc, w, arg);
    if (D{x + c, y, 2 * w + wc}.beyond(H * 9 / 4)) {
      stats[0]++;
      return;
    }
    I rad = w + wc;
    for (int d = 1; d <= (eight ? 4 : 3); d++) {
      if ((d == 2 && rad > H / 4) || (d == 3 && rad > H / 16) ||
          (d == 4 && rad > H / 256))
        break;
      if (solve(d) || (eight && beta == 1 && arg == 7 && d == 4 &&
                       rad <= H / 512 && mid())) {
        stats[d]++;
        return;
      }
    }
    if (rad <= H / (eight ? 4096 : 512)) {
      if (miss++ < 8)
        printf("miss %ld %ld %ld rad %ld\n", long(c), long(x), long(y),
               long(rad));
      return;
    }
    if (wc >= w)
      for (int i : {-1, 1})
        visit(c + wc / 2 * i, x, y, wc / 2, w);
    else
      for (int i : {-1, 1})
        for (int j : {-1, 1})
          visit(c, x + w / 2 * i, y + w / 2 * j, wc, w / 2);
  }
  bool run(int a, bool ext) {
    eight = ext;
    arg = a;
    visit(0, 0, 0, 2 * H, 4 * H);
    printf("A beta=%d angle=%d boxes=%ld miss=%ld counts=", beta, arg, long(nb),
           long(miss));
    for (int i = 0; i < (eight ? 5 : 4); ++i)
      printf("%ld,", long(stats[i]));
    printf(" nodes=%lld\n", nodes);
    fflush(stdout);
    return !miss;
  }
};
#include <string>
int main(int argc, char **argv) {
  bool eight = argc > 1 && std::string(argv[1]) == "eight";
  int j = eight ? 2 : 1;
  int angles[2][3] = {{2, 4, 8}, {1, 5, 7}};
  bool ok = true;
  int n = 0;
  for (int i = 0; i < 6; i++) {
    if (argc > j && atoi(argv[j]) != i)
      continue;
    ok &= Axis(i / 3).run(angles[eight][i % 3], eight);
    ++n;
  }
  return ok && n ? 0 : 1;
}
