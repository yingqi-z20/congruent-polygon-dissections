// Limiting threefold configurations. Only Root, Record and integer bounds
// participate in accepting a terminal box. Search merely supplies candidates.
#include "../../h3/exact.hpp"
#include "root.inc"
#include <deque>
#include <iostream>
#include <memory>
#include <unordered_map>

namespace lim {
constexpr int A = 0, Y = 1, V = 2, R = 3, F = 4;
struct Region {
  array<I, 5> m{}, d{};
  I lo(int j) const { return m[j] - d[j]; }
  I hi(int j) const { return m[j] + d[j]; }
  double at(int j) const { return double(m[j]) / H; }
};
struct Seed {
  I angle, depth,
      phase;  // angle in sixths, depth in units of -Re t, phase in thirds.
  int forced; // -1 for an arbitrary point, 0 for X+SX, 1 for Y.
  void validate() const {
    must(0 <= angle && angle <= 3 * H && abs(depth) <= 6 * H && 0 <= phase &&
         phase <= 3 * H);
    must(forced >= -1 && forced <= 1);
    if (forced >= 0)
      must(phase == 0 && depth == 0 && (forced ? angle == 0 : angle > H));
  }
};

struct Search {
  bool slow;
  double a, g, l, phase, eps, init;
  C w[3], r[2], t[2];
  vector<Obs> obs;
  int flags = 3;
  struct Q {
    C z;
    int d;
    K id;
    C b;
    int i;
  };
  void start(const Region &b, bool mode) {
    slow = mode;
    a = b.at(A);
    g = slow ? 0 : b.at(R);
    l = slow ? b.at(R) : 0;
    phase = b.at(F);
    for (int j = 0; j < 3; j++)
      w[j] = polar(1., 2 * pi * j / 3);
    t[0] = C(-1, b.at(Y));
    t[1] = conj(t[0]);
    r[0] = polar(1., pi * b.at(V) / 3);
    r[1] = conj(r[0]);
  }
  template <bool T> bool seeing(Q q, int k, int need) {
    C x = a + w[k] * q.z;
    double d = real(conj(w[k] * q.b) * x) + 0.5 * g * norm(x);
    if (slow) {
      double f = init + q.i * phase + k / 3.;
      f -= floor(f);
      d += l * 4 * f * (1 - f);
    }
    if (need ? d >= -eps : d <= eps)
      return false;
    if (T)
      obs.push_back({q.id, k, need, 0});
    return true;
  }
#include "search.inc"
  template <bool T> bool find(Seed h, int d) {
    if (T)
      obs.clear();
    C base = polar(1., pi * h.angle / (3 * H));
    init = double(h.phase) / (3 * H);
    Q q = {h.forced < 0 ? -double(h.depth) / H * base : C(-a), d, 0, base, 0};
    if (h.forced == 1)
      return noA<T>(q, -1, 1);
    if (h.forced == 0)
      return noEdge<T>(q, 6, 1) && noEdge<T>(q, 9, 1);
    return noA<T>(q, -1, 1) && noA<T>(q, -1, 0);
  }
  bool search(Seed h, int d, double gap) {
    eps = gap;
    return find<false>(h, d) && find<true>(h, d);
  }
};

I up(W a, I d = H) {
  must(a >= 0 && d > 0);
  return I((a + d - 1) / d);
}
struct Coord {
  // Coefficients of 1,a,y, of the derivative, and of a bound on |second
  // derivative|.
  I z[3]{}, g[3]{}, h[3]{};
  void add(int j, I u, I v, int f) {
    z[j] += u;
    g[j] -= f * v;
    h[j] += f * f;
  }
  pair<I, I> bounds(const Region &b, I offset, I rad) const {
    I m = z[0] * H + z[1] * b.m[A] + z[2] * b.m[Y];
    I x = abs(z[1]) * b.d[A] + abs(z[2]) * b.d[Y];
    I v = g[0] * H + g[1] * b.m[A] + g[2] * b.m[Y];
    I y = abs(g[1]) * b.d[A] + abs(g[2]) * b.d[Y];
    I bound = h[0] * H + h[1] * b.hi(A) + h[2] * b.hi(Y);
    I total = abs(offset) + rad;
    I center = m / U + I(W(v) * offset / (H * U));
    I e = 40 + up(x, U) + up(W(abs(v)) * rad + W(y) * total, H * U) +
          up(W(bound) * total * total, 2 * H * H);
    return {center - e, center + e};
  }
};
struct Checkpoint {
  Coord re, im;
  int i = 0;
  I phase;
  bool inside;
  Checkpoint(Seed h, Obs ob, I anchor) : inside(ob.need) {
    // Relative to the final unit direction B*u^i*w^k.
    auto add = [&](int j, I sign, int f, I alpha) {
      must(abs(f) <= MAXD);
      I j0 = alpha + f * anchor - h.angle;
      I u = sign * Trig::cosine(2 * j0, H);
      I v = sign * Trig::cosine(3 * H - 2 * j0, H);
      re.add(j, u, v, f);
      im.add(j, v, -u, f);
    };
    if (h.forced >= 0)
      add(1, -1, 0, 0);
    else
      re.z[0] -= I(W(h.depth) * U / H);
    K s = ob.id, stack = 0;
    int n = 0;
    while (s) {
      must((s % 16) >= 1 && (s % 16) <= 12 && ++n <= MAXD);
      stack = stack * 16 + s % 16;
      s /= 16;
    }
    while (stack) {
      int e = int(stack % 16) - 1, k = e % 3, sg = e % 6 < 3 ? 1 : -1,
          dir = e < 6 ? 1 : -1;
      stack /= 16;
      int power = -(i + (dir > 0 ? sg : 0));
      add(0, -dir, power, -2 * k * H);
      add(2, dir * sg, power, -2 * k * H + 3 * H / 2);
      i += sg * dir;
    }
    add(1, 1, -i, -2 * ob.k * H);
    phase = h.phase + ob.k * H;
  }
  bool covers(const Region &b, bool slow, I offset, I rad) const {
    auto p = re.bounds(b, offset, rad);
    I m = inside ? p.second : -p.first;
    if (slow) {
      I d = abs((phase + 3 * i * b.m[F]) % (3 * H));
      d = min(d, 3 * H - d);
      I r = 3 * abs(i) * b.d[F];
      I z = inside ? min(3 * H / 2, d + r) : max(I(0), d - r);
      W q = W(4) * z * (3 * H - z) * (inside ? b.hi(R) : b.lo(R));
      m += inside ? up(q, 9 * H * H) : -I(q / (9 * H * H));
    } else {
      auto q = im.bounds(b, offset, rad);
      auto edge = [&](pair<I, I> x) {
        if (inside)
          return max(abs(x.first), abs(x.second));
        return max(I(0), max(x.first, -x.second));
      };
      I x = edge(p), y = edge(q);
      W u = (W(x) * x + W(y) * y) * (inside ? b.hi(R) : b.lo(R));
      m += inside ? up(u, 2 * H * H) : -I(u / (2 * H * H));
    }
    return m < 0;
  }
};
struct Record {
  I anchor;
  vector<Checkpoint> pts;
  Seed seed;
  int depth;
  Record(const Region &b, Seed h, const vector<Obs> &obs, int d)
      : anchor(b.m[V]), seed(h), depth(d) {
    h.validate();
    must(!obs.empty() && Root::impossible(obs, h.forced));
    for (auto ob : obs)
      pts.emplace_back(h, ob, anchor);
  }
  bool covers(const Region &b, bool slow) {
    if (abs(b.m[V] - anchor) + b.d[V] > H / 4)
      return false;
    I offset = I(W(b.m[V] - anchor) * 10471975511966LL / 10000000000000LL);
    I rad = up(W(105) * b.d[V], 100) + 2;
    for (size_t j = 0; j < pts.size(); j++)
      if (!pts[j].covers(b, slow, offset, rad)) {
        if (j)
          swap(pts[0], pts[j]);
        return false;
      }
    return true;
  }
};
} // namespace lim

namespace lim {
struct Solver {
  bool slow;
  int ratio;
  I target;
  int cap;
  Search s;
  deque<Record> known;
  I leaves = 0, failed = 0, created = 0, trials = 0, byDomain = 0, nodes = 0;
  int maxdepth = 0;
  bool outside(const Region &b) const {
    I a = b.hi(A), y = b.lo(Y), r = b.lo(R);
    if (3 * b.lo(A) > 2 * H || 3 * b.hi(Y) * b.hi(Y) < H * H)
      return true;
    if (ratio * ratio * a * a < H * H + y * y)
      return true;
    // The signed eight-point test in 六十度.md.
    if (ratio <= 4 && 100 * b.lo(A) >= 48 * H && 100 * b.hi(A) <= 52 * H &&
        100 * y >= 165 * H && 100 * b.hi(Y) <= 180 * H &&
        100 * (abs(b.m[V]) - b.d[V]) >= 96 * H)
      return true;
    // The enlarged angular neighborhood and exact double equality test.
    if (ratio == 5 && 100 * b.lo(A) >= 34 * H &&
        100 * y >= 140 * H && 100 * b.hi(Y) <= 245 * H &&
        100 * (abs(b.m[V]) - b.d[V]) >= 90 * H)
      return true;
    // The two domains verified by check_sector.py --sixth.
    if (ratio == 6 && 100 * b.lo(A) >= 29 * H &&
        100 * y >= 140 * H && 100 * b.hi(Y) <= 245 * H &&
        100 * (abs(b.m[V]) - b.d[V]) >= 90 * H)
      return true;
    if (ratio == 6 && 100 * b.lo(A) >= 46 * H &&
        100 * y >= 240 * H && 100 * b.hi(Y) <= 265 * H &&
        100 * (b.m[V] - b.d[V]) >= 90 * H)
      return true;
    if (slow)
      return 16 * r > 27 * a;
    I k = max(I(0), H - a), l = b.lo(A);
    return W(r) * (k * k + l * l + y * y) > W(2 * (H - l)) * H * H;
  }
  I width(const Region &b, int j) const {
    I v = b.d[j];
    if (j == V)
      return 3 * v;
    if (j == F)
      return slow ? up(W(v) * min(8 * H, 4 * b.hi(R))) : 0;
    return v;
  }
  bool reuse(const Region &b, int sz = 1000) {
    for (int k = 0; k < min(sz, int(known.size())); k++) {
      if (known[k].covers(b, slow)) {
        if (k)
          swap(known[0], known[k]);
        return true;
      }
    }
    return false;
  }
  int attempt(const Region &b, const Region &thin, Seed h, int d, double gap) {
    trials++;
    if (!s.search(h, d, gap))
      return 0;
    Record m(b, h, s.obs, d);
    if (!m.covers(thin, slow))
      return 0;
    created++;
    maxdepth = max(maxdepth, d);
    bool complete = m.covers(b, slow);
    known.push_front(std::move(m));
    if (known.size() > 100)
      known.pop_back();
    return complete ? 2 : 1;
  }
  int propose(const Region &b, I w) {
    Region thin = b;
    if (w > target)
      for (auto &d : thin.d)
        d /= 6;
    if (w > target && reuse(thin, 12))
      return 1;
    double z = double(w) / H;
    s.start(b, slow);
    for (int d = 1; d <= cap; d++) {
      if (d >= 3 && z > .25)
        break;
      if (d >= 4 && z > .10)
        break;
      if (d >= 5 && z > .045)
        break;
      if (d >= 6 && z > .018)
        break;
      if (d >= 7 && z > .007)
        break;
      double gap = max(1.e-5, z * (d < 3 ? .95 : d <= 4 ? 1.5 : 2.2));
      for (int j = 0; j <= 8; j++) {
        Seed h = {j ? H + H * j / 4 : 0, 0, 0, j ? 0 : 1};
        int v = attempt(b, thin, h, d, gap);
        if (v)
          return v;
      }
      if (d == 1)
        continue;
      int N = d <= 3 ? 8 : (d == 4 ? 16 : 32);
      for (int j = 1; j < 2 * N; j += 2) {
        Seed h = {H + j * H / N, 0, 0, 0};
        int v = attempt(b, thin, h, d, gap);
        if (v)
          return v;
      }
      int count = slow && b.hi(R) > H / 40 && d >= 4 ? 3 : 1;
      for (int f = 0; f < count; f++) {
        I phase = slow ? f * H : 0;
        for (int k = 0; k <= N; k++) {
          I angle = 3 * H * k / N;
          double chi = pi * angle / (3 * H);
          double sag = slow ? 4 * s.l * f / 3. * (1 - f / 3.) : 0;
          for (double depth :
               {0.005, 0.08, 0.25, 0.5, 0.8, 1.25, 1.5, 2.3, 2.5, 2.75}) {
            if (d == 2 && depth > .09)
              break;
            double t = depth + s.a * cos(chi) + sag;
            Seed h = {angle, I(round(t * H)), phase, -1};
            int v = attempt(b, thin, h, d, gap);
            if (v)
              return v;
          }
        }
      }
    }
    return 0;
  }
  void visit(Region b) {
    nodes++;
    if (outside(b)) {
      ++byDomain;
      ++leaves;
      return;
    }
    if (reuse(b)) {
      ++leaves;
      return;
    }
    int k = 0;
    for (int j = 1; j < 5; j++)
      if (width(b, j) > width(b, k))
        k = j;
    I w = width(b, k);
    if (w <= H / 2 && propose(b, w) == 2) {
      ++leaves;
      return;
    }
    if (w <= target || b.d[k] % 2) {
      ++failed;
      ++leaves;
      if (failed <= 5000) {
        for (int j = 0; j < 5; j++)
          printf("%.9f ", b.at(j));
        printf("w %lld n %lld\n", (long long)w, (long long)nodes);
      }
      return;
    }
    b.d[k] /= 2;
    b.m[k] -= b.d[k];
    visit(b);
    b.m[k] += 2 * b.d[k];
    visit(b);
  }
  void run(int m, int j) {
    must(m > 0 && m <= H && H % m == 0 && j >= 0 && j < m);
    must(ratio >= 2 && ratio <= 6 && target > 0 && 0 < cap && cap <= MAXD);
    visit({{H / 2, 2 * H, -H + (2 * j + 1) * (H / m), H, slow ? H / 2 : 0},
           {H / 2, 2 * H, H / m, H, slow ? H / 2 : 0}});
    fprintf(
        stderr,
        "slow %d ratio 1/%d band %d/%d target %lld cap %d leaves %lld domain "
        "%lld made %lld trials %lld maxdepth %d open %lld time %.3f\n",
        int(slow), ratio, j, m, (long long)target, cap, (long long)leaves,
        (long long)byDomain, (long long)created, (long long)trials, maxdepth,
        (long long)failed, double(clock()) / CLOCKS_PER_SEC);
  }
};
} // namespace lim
int main(int argc, char **argv) {
  must(argc == 7);
  lim::Solver sol;
  sol.slow = bool(atoi(argv[1]));
  sol.ratio = atoi(argv[2]);
  int den = atoi(argv[3]);
  must(den > 0 && den <= H);
  sol.target = H / den;
  sol.cap = atoi(argv[4]);
  sol.run(atoi(argv[5]), atoi(argv[6]));
  return sol.failed ? 1 : 0;
}
