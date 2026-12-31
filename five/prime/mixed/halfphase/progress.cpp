#include "spans.hpp"
using namespace Orbit;
namespace {
struct Filter {
  vector<Board> board;
  Range r[5];
  Spans s[5];
  int depth, maxsize, layers;
  int calls, limit, timed, l, cap, hmax = 0;
  Filter(int d, int sz, int lim) : depth(d), maxsize(sz), limit(lim), timed(0) {
    ck(depth >= 7 && depth <= 16 && maxsize >= 64 && maxsize <= 8192);
    for (int j = 1; j <= 4; j++)
      board.emplace_back(j);
  }
  void setup(Angles u, int lam) {
    l = lam;
    cap = maxsize;
    if (u.a.lo() > 0)
      cap = min(maxsize, max(256, 3 * N / u.a.lo()));
    if (l <= 3 * N / 200 + 2)
      return;
    for (auto &b : board) {
      b.setup(u, l);
      // For the root at a polygon vertex, every nonzero index has
      // phase at distance at least 1/h from zero.  This is used only
      // under the extra hypothesis h <= hmax.
      if (hmax) {
        for (int j = 0; j < b.n / 2; ++j) {
          auto [x, y] = b.xy[j];
          if ((u.a * x - u.b * y).dlow() > 0 && I(b.upper[j]) * hmax < N)
            b.upper[j] = -1;
        }
      }
    }
    layers = 0;
    for (int size : {64, 128, 256, 512, cap}) {
      int n = min(size, cap);
      s[layers].setup(n, u, l);
      r[layers].setup(n, u, l);
      ++layers;
      if (n == cap)
        break;
    }
  }
  bool test(Band a, Band b, int j) {
    if (!s[j].run(a, b))
      return false;
    for (int m = 2; m <= 8; m++) {
      if (((s[j].X.a - s[j].X.b) * m).dlow() == 0)
        continue;
      if ((a * m).dhigh() < N / 5 && (b * m).dhigh() < N / 5 &&
          !r[j].run(a, b, m, 0, 200))
        return false;
    }
    return true;
  }
  bool search(Band a, Band b, int dep) {
    if (++calls > limit) {
      ++timed;
      return true;
    }
    int rad = dep >= 8 ? 4 : dep >= 5 ? 2 : 1;
    for (int i = 0; i < rad; i++)
      if (!board[i].phases(a, b))
        return false;
    if (dep == depth) {
      for (int j = 1; j < layers; j++)
        if (!test(a, b, j))
          return false;
      return true;
    }
    if ((dep == 5 || dep == 7 || dep == 9 || dep == 11) &&
        !test(a, b, min(layers - 1, (dep - 5) / 2)))
      return false;
    for (int i : {-1, 1})
      for (int j : {-1, 1})
        if (search(a.child(i), b.child(j), dep + 1))
          return true;
    return false;
  }
  bool solve(Angles u, int lam) {
    calls = 0;
    setup(u, lam);
    if (l <= 3 * N / 200 + 2)
      return true;
    return search({Q, Q}, {H, H}, 1);
  }
};
} // namespace
int main(int ac, char **av) {
  ck(ac == 5 || ac == 6);
  init();
  int d = atoi(av[1]);
  ck(d >= 64 && d <= N / 2 && N % (2 * d) == 0);
  Filter C(atoi(av[2]), atoi(av[3]), atoi(av[4]));
  if (ac == 6) {
    C.hmax = atoi(av[5]);
    ck(C.hmax >= 3200 && C.hmax <= N);
  }
  int a, b, z, mask, x, y;
  I total = 0, rows = 0;
  auto u = [&](int k) -> Band {
    ck(k >= 0 && k < d);
    return {(2 * k + 1) * (N / d / 2), N / d / 2};
  };
  while (cin >> a) {
    ck(bool(cin >> b >> z >> mask >> x >> y));
    ck(mask > 0 && mask < 16);
    Angles A{u(a), u(b), u(z)};
    int m = 0;
    for (int t = 0; t < 4; t++)
      if ((mask >> t) & 1) {
        ++rows;
        if (C.solve(A.lift(t / 2), A.bound(2 * (t % 2) - 1)))
          m |= 1 << t;
        total += C.calls;
      }
    if (m)
      cout << a << " " << b << " " << z << " " << m << " 0 0\n";
  }
  ck(cin.eof());
  cerr << rows << " checks " << total << " nodes " << C.timed << " limits\n";
}
