// Case A with all rotations. Merge both choices of beta locally when be=2.
// Allowing these extra options can only prevent a successful exclusion.
// neg counts remaining recursive calls along zero-valued edges.  A skipped
// zero-valued edge is always considered possible.
#include "six_local.hpp"
struct Axis : Auto {

  Axis(int be) : Auto(0, be == 2 ? 0 : be) {
    if (be == 2) {
      Auto b(0, 1);
      for (int j = 0; j < 12; j++)
        q[j] |= b.q[j] << 16;
      for (int j = 0; j < 6; j++) {
        Y[j] |= b.Y[j] << 16;
        Z[j] |= b.Z[j] << 16;
      }
      all = ~0u;
      beta = 2;
    }
  }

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
  bool fit(D z, int d, int from = -1, int req = 0, bool root = false,
           int neg = 1) {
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
      if (!val) {
        if (!neg || d < 2)
          return true;
        if (j >= 12 && d == 2 && h.p[id[j - 12]] != 2)
          return true;
      }
      int &f = memo[j][val];
      if (f)
        return f > 0;
      int i = j % 12, s = i / 6;
      D a = j < 12 ? z.rot(u[s]) + t[i] : (z - t[i]).rot(u[s ^ 1]);
      f = fit(a, d - 1, (j + 12) % 24, val, false, neg - (!val)) ? 1 : -1;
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

  I stats[5] = {}, nb = 0, miss = 0;
  int recent = -1;
  bool solve(int d, int b) {
    if (recent >= 0 && !fit(poly.V[recent] - shift, d, -1, 0, true, b))
      return true;
    for (int i = 0; i < 9; i++) {
      if (!fit(poly.V[i] - shift, d, -1, 0, true, b)) {
        recent = i;
        return true;
      }
    }
    return false;
  }
  bool extra = false;
  struct Trial {
    int j = 0, i = 0, n = 1, d = 0, b = 0;
  };
  Trial last;
  bool scan(Trial x) {
    if (!x.d || fit(poly.edge(x.j, x.i, x.n) - shift, x.d, -1, 0, true, x.b))
      return false;
    last = x;
    return true;
  }
  bool mid(int b, int d = 4, int up = 8) {
    for (int n = 2; n <= up; n *= 2)
      for (int i = 1; i < n; i += 2)
        for (int j = 0; j < 9; j++)
          if (scan({j, i, n, d, b}))
            return true;
    return false;
  }
  bool more(I rad) {
    if (!extra || rad > H / 128)
      return false;
    if (scan(last))
      return true;
    if (rad <= H / 128 && (scan({1, 1, 4, 3, 1}) || scan({8, 3, 16, 4, 0}) ||
                           scan({0, 13, 16, 4, 0})))
      return true;
    if (rad <= H / 512 && mid(1, 3))
      return true;
    if (rad <= H / 1024 && (mid(0, 4, 32) || mid(1, 4)))
      return true;
    if (rad <= H / 4096 && (mid(3, 4) || solve(5, 1)))
      return true;
    return false;
  }
  void visit(I c, I x, I y, I wc, I w, I a, I da) {
    if (miss)
      return;
    if (nodes > 30000000000LL) {
      printf("budget\n");
      miss++;
      return;
    }
    if (nb % 100000 == 99999) {
      fprintf(stderr, "%ld boxes, %lld nodes (c,x,y,a)=(%ld,%ld,%ld,%ld)\n",
              long(nb + 1), nodes, long(c), long(x), long(y), long(a));
      fflush(stderr);
    }
    ++nb;
    if (abs(c) > wc + 5 * H / 4 || abs(x) > w + 4 * H || abs(y) > w + 4 * H ||
        abs(c) + wc <= H * 3 / 50) {
      stats[0]++;
      return;
    }
    setup(c, x, y, wc, w, 0);
    u[0] = unit(a, da);
    u[1] = u[0].conj();
    if (D{x + c, y, 2 * w + wc}.beyond(H * 9 / 4)) {
      stats[0]++;
      return;
    }
    I rad = w + wc + da;
    for (int d = 1; d <= 4; d++) {
      if ((d == 2 && rad > H / 4) || (d == 3 && rad > H / 16) ||
          (d == 4 && rad > H / 128))
        break;
      if (solve(d, 0) || (d == 2 && solve(d, 1)) || (d == 3 && solve(d, 1)) ||
          (d == 4 && solve(d, 1)) || (d == 4 && rad <= H / 512 && mid(0)) ||
          (d == 4 && more(rad)) || (d == 4 && rad <= H / 2048 && solve(d, 3))) {
        stats[d]++;
        return;
      }
    }
    if (rad <= H / (extra ? 16384 : 4096)) {
      if (miss++ < 8)
        printf("miss %ld %ld %ld rad %ld a %ld da %ld\n", long(c), long(x),
               long(y), long(rad), long(a), long(da));
      return;
    }
    if (da > w && da > wc) {
      for (int i : {-1, 1})
        visit(c, x, y, wc, w, a + i * da / 2, da / 2);
    } else if (wc >= w)
      for (int i : {-1, 1})
        visit(c + wc / 2 * i, x, y, wc / 2, w, a, da);
    else
      for (int i : {-1, 1})
        for (int j : {-1, 1})
          visit(c, x + w / 2 * i, y + w / 2 * j, wc, w / 2, a, da);
  }

  bool run(I a, I da) {

    extra = std::abs(a - 7 * H / 2) <= H / 64;
    visit(0, 0, 0, 2 * H, 4 * H, a, da);

    printf("beta=%d a=%ld da=%ld boxes=%ld miss=%ld cnt=", beta, long(a),
           long(da), long(nb), long(miss));
    for (int i = 0; i < 5; i++)
      printf("%ld,", long(stats[i]));
    printf(" nodes=%lld\n", nodes);
    fflush(stdout);
    return !miss;
  }
};

int main(int argc, char **argv) {
  if (argc != 4)
    return 2;
  int be = atoi(argv[1]), level = atoi(argv[2]), id = atoi(argv[3]);
  if (be < 0 || be > 2 || level < 4 || level > 16 || id < 0 ||
      id >= 9 * (1 << (level - 1)))
    return 2;
  I da = H >> (level + 1);
  return !Axis(be).run((2 * id + 1) * da, da);
}
