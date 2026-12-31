#include "points.hpp"
#include "sphere.hpp"
#include "zgate.hpp"
#include <ctime>
struct Solver {
  int beta, den, lim;
  I radius2 = 0;
  bool disk = false;
  Sphere unit;
  bool covers(Cert &a, const Box &b, bool thorough = true) {
    return disk ? unit.covers(a, b) : a.covers(b, thorough);
  }
  Gate gate;
  Disc disc;
  Test test;
  Verify verify;
  deque<unique_ptr<Cert>> bank;
  I total = 0, open = 0, created = 0, probes = 0, trials = 0, skip = 0;
  int depth = 0;
  Tree tree;

  Solver(int b, int d, int l)
      : beta(b), den(d), lim(l), disc(b), test(b, 6), verify(b) {
    require(d > 0 && d <= H && l >= 2 && l <= Dmax);
  }
  I width(const Box &b, int j) const {
    if (j == V)
      return b.w[V] * (H + b.bound(A) + b.bound(B) + b.bound(E)) / (3 * H);
    if (j == F)
      return b.w[F] * b.high(L) / (2 * H);
    if (j == L && disk)
      return 2 * b.w[L];
    if (j == L)
      return b.w[L] * 2 / 3;
    return b.w[j];
  }
  bool reuse(const Box &b) {
    int n = 0;
    for (auto it = bank.begin(); it != bank.end(); it++) {
      if (covers(**it, b, n < 6)) {
        if (it != bank.begin())
          rotate(bank.begin(), it, it + 1);
        return true;
      }
      if (++n >= 24)
        break;
    }
    return false;
  }
  int attempt(const Box &b, int d, I theta, I phase, double eps) {
    trials++;
    int range = d <= 3 ? 1 : d <= 6 ? 2 : d <= 9 ? 3 : 5;
    test.setup(range, 1, b.at(E), C(b.at(A), b.at(B)), 60 * b.at(V),
               60 * double(theta) / H, disk ? 0 : b.at(L), b.at(F) / 6,
               double(phase) / (6 * H), eps);
    double x;
    int ix = test.find(d, tree, x);
    if (ix < 0)
      return 0;
    created++;
    int i = ix / 2 - range, j = ix % 2;
    Seed s = {theta + i * b.m[V] + 3 * j * H, phase + i * b.m[F] + 3 * j * H};
    auto cert = make_unique<Cert>(verify, tree, s, b);
    depth = max(depth, cert->degree);
    bool ok = covers(*cert, b);
    bank.push_front(std::move(cert));
    if (bank.size() > 96)
      bank.pop_back();
    return ok ? 2 : 1;
  }
  int tryPoints(const Box &b, double w, int d) {
    disc.setup(b, max(1.e-5, 1.1 * w));
    int N = d == 1 ? 12 : d == 2 ? (w < .018 ? 48 : 24) : 24;
    int used = 0;
    for (int j = 0; j <= N; j++) {
      I th = 3 * H * ((j * (N == 24 ? 7 : N == 48 ? 15 : 5)) % (N + 1)) / N;
      for (double x : {max(1.35 * w, .012), .075, .16, .3, .5, .8, 1.25}) {
        I y = 0;
        if (x < disc.eps)
          continue;
        trials++;
        if (!disc.find(th, x, d, tree, y))
          continue;
        created++;
        auto cert = make_unique<Cert>(verify, tree, Seed{th, 0}, b);
        cert->lift = y;
        depth = max(depth, cert->degree);
        bool ok = covers(*cert, b);
        bank.push_front(std::move(cert));
        if (bank.size() > 96)
          bank.pop_back();
        if (ok)
          return 2;
        if (++used >= (w > .04 ? 1 : 4))
          return 1;
      }
    }
    return used ? 1 : 0;
  }
  bool propose(const Box &b, double w) {
    probes++;
    if (disk && b.high(L) >= H / 64) {
      int h = tryPoints(b, w, 1);
      if (h == 2 || (h && w > .02))
        return h == 2;
    }
    int cap = w > .35    ? 2
              : w > .13  ? 3
              : w > .06  ? 4
              : w > .022 ? 5
              : w > .009 ? 7
              : w > .004 ? 9
                         : lim;
    cap = min(cap, lim);
    int initial = cap >= 4 ? 4 : cap;
    for (int e = 0; e <= 2; e++) {
      int n = e == 0 ? 3 : e == 1 ? 5 : 10;
      if (e == 1 && disk && w <= .16 && b.high(L) > H / 128) {
        int h = tryPoints(b, w, 2);
        if (h == 2 || (h && w > .02))
          return h == 2;
      }
      if (e && w > .14)
        break;
      if (e == 2 && w > .025)
        break;
      int d = e == 0 ? initial : cap;
      for (int j = 0; j < n; j++) {
        I th = H * (2 * j + 1) / (2 * n), ph = (e == 0 || !b.high(L)) ? 0
                                               : e == 1 ? H
                                                        : H * (j % 6);
        double margin = max(1.e-6, (e == 0 ? 1.0 : e == 1 ? 1.5 : .5) * w);
        int v = attempt(b, d, th, ph, margin);
        if (v == 2)
          return true;
        if (v && w > .055)
          return false;
      }
    }
    if (disk && w < .005 && b.high(L) > H / 128 && tryPoints(b, w, 3) == 2)
      return true;
    return false;
  }
  void visit(Box b) {
    total++;
    if (radius2) {
      auto square = [&](int j) {
        I u = max<I>(0, abs(b.m[j]) - b.w[j]);
        return u * u;
      };
      if (square(E) > radius2 || square(A) + square(B) > radius2) {
        skip++;
        return;
      }
    }
    I w = 0;
    int k = 0;
    for (int j = 0; j < 6; j++)
      if (width(b, j) > w)
        k = j, w = width(b, j);
    if (disk && (b.low(L) * max(H, abs(b.m[E]) - b.w[E] + H) > 5 * H * H / 4)) {
      skip++;
      return;
    }
    if (!disk && b.low(L) * 10 > max(20 * H, 18 * max(abs(b.high(E) + H / 2),
                                                      abs(b.low(E) + H / 2)))) {
      skip++;
      return;
    }
    if (w <= 2 * H && reuse(b))
      return;
    if (w <= H && gate.excluded(b, disk)) {
      skip++;
      return;
    }
    if (w <= H / 2 && propose(b, double(w) / H))
      return;
    if (w <= H / den || b.w[k] % 2) {
      open++;
      if (open <= 10000) {
        for (I x : b.m)
          printf("%.8f ", double(x) / H);
        for (I x : b.w)
          printf("%.8f ", double(x) / H);
        printf("%lld\n", total);
      }
      return;
    }
    b.w[k] /= 2;
    b.m[k] -= b.w[k];
    visit(b);
    b.m[k] += 2 * b.w[k];
    visit(b);
  }
  void run(int R, int slow, int n, int j) {
    if (R < 0) {
      require(R >= -9);
      radius2 = -I(R) * H * H;
      R = radius2 <= H * H ? 1 : radius2 <= 4 * H * H ? 2 : 3;
    }
    require(0 <= slow && slow <= 2);
    require(n > 0 && n <= H && H % n == 0 && j >= 0 && j < n && R >= 1 &&
            R <= 3);
    I h = H * R;
    Box b;
    b.m = {0,
           0,
           h / 2,
           3 * H / n * (2 * j + 1),
           slow ? 4 * H : 0,
           slow ? 3 * H : 0};
    b.w = {h, h, h / 2, 3 * H / n, slow ? 4 * H : 0, slow ? 3 * H : 0};
    disk = (slow == 2);
    if (disk) {
      b.m[L] = b.w[L] = H;
      b.m[F] = b.w[F] = 0;
    }
    visit(b);
    stats();
  }
  void stats() {
    fprintf(stderr,
            "nodes %lld ignored %lld searches %lld attempts %lld made %lld "
            "depth %d open %lld cpu %.3fs\n",
            total, skip, probes, trials, created, depth, open,
            double(clock()) / CLOCKS_PER_SEC);
  }
};
int main(int argc, char **argv) {
  require(argc == 8);
  Solver s(atoi(argv[1]), atoi(argv[2]), atoi(argv[3]));
  s.run(atoi(argv[4]), atoi(argv[5]), atoi(argv[6]), atoi(argv[7]));
  return s.open ? 1 : 0;
}
