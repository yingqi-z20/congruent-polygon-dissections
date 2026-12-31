#pragma once
#include "audit.hpp"
#include <iomanip>
#include <iostream>
#include <numeric>
#include <sstream>
namespace Orbit {
constexpr int N = 1 << 20;
constexpr int H = N / 2, Q = N / 4;
constexpr int drift = (N + 9599) / 9600, column = (N + 4799) / 4800;
inline int distance(int x) { return abs(((x + H) & (N - 1)) - H); }
inline int cosine[H + 1];
inline void init() {
  constexpr I W = 64LL * N, P = (3141592654LL * W + 999999999) / 1000000000;
  for (int i = 0; i <= H; ++i) {
    I x = (2 * P * i + N - 1) / N;
    I y = (x * x + W - 1) / W;
    I v = W;
    for (I d = 18; d >= 2; d -= 2)
      v = W - v * y / (W * d * (d - 1));
    cosine[i] = max<I>(-N, v / 64 - 3);
  }
}
inline int cost(int t) { return N - cosine[min(t + drift, H)]; }
struct Band {
  int x = 0, r = 0;
  inline int lo() const { return x - r; }
  inline int hi() const { return x + r; }
  inline int dlow() const { return max(0, distance(x) - r); }
  inline int dhigh() const { return min(H, distance(x) + r); }
  inline Band operator+(Band s) const { return {x + s.x, r + s.r}; }
  inline Band operator-(Band s) const { return {x - s.x, r + s.r}; }
  inline Band operator*(int y) const { return {x * y, r * abs(y)}; }
  inline Band child(int s) const {
    ck(r % 2 == 0);
    return {x + s * (r / 2), r / 2};
  }
  inline Band right(int j) const { return {x + j, r}; }
};
struct Angles {
  Band a, b, z;
  Angles lift(int t) const { return {a, b, z.right(t * N)}; }
  int bound(int sign) const {
    array<int, 3> l = {a.lo(), b.lo(), N - a.hi() - b.hi()};
    array<int, 3> u = {a.hi(), b.hi(), N - a.lo() - b.lo()};
    sort(l.begin(), l.end());
    sort(u.begin(), u.end());
    int g = min({Q, u[1], N - 2 * l[1], u[2] - l[0]});
    ck(g >= 0);
    int q = -N;
    for (Band d : {a * (-1) - z, b - z}) {
      if (d.dhigh() + (28 * N + 3199) / 3200 > H)
        continue;
      int t = sign * (((d.x + H) & (N - 1)) - H) - d.r - (15 * N + 3199) / 3200;
      q = max(q, cosine[(H - t + 1) / 2]);
    }
    return cosine[(g + 1) / 2] + q - 3;
  }
};
inline bool ok(int q, int val, int lam) {
  return I(4) * q * (N - q) * lam <= I(val) * N * N;
}
// The floating prediction may only enlarge the integer upper bound.
inline int limit(int val, int lam) {
  if (val >= lam)
    return H;
  int d = int(H * (1 - sqrt(1. - double(val) / lam)));
  d = clamp(d, 0, H);
  while (d < H && ok(d + 1, val, lam))
    d++;
  return d;
}
struct Board : Engine {
  vector<unsigned char> allowed, pass;
  vector<int> upper;
  Board(int r) : Engine(r), allowed(cn), pass(n / 2), upper(n / 2) {
    maxsteps = 200;
  }
  bool endpoints(const Angles &a) {
    for (int sign : {1, -1}) {
      if (!run(
              [&](int u) {
                auto [i, j] = xy[u / 2];
                Band t = (a.a * i - a.b * j + a.z * (u % 2)) * sign;
                int k = ((t.x + Q) & (N - 1)) - Q;
                return k - t.r < H && k + t.r >= 0;
              },
              0))
        return false;
    }
    return true;
  }
  void setup(const Angles &a, int lam, Band t = {}) {
    for (int u = 0; u < n / 2; u++) {
      auto [i, j] = xy[u];
      Band v = a.a * i - a.b * j + t;
      upper[u] = limit(cost(v.dhigh()), lam);
      if (2 * u < cn)
        for (int s = 0; s < 2; s++) {
          Band z = v * 2 + a.z * (2 * s - 1);
          int m = abs(((z.x + N) & (2 * N - 1)) - N);
          allowed[2 * u + s] = m + z.r + 2 * column >= H;
        }
    }
  }
  bool phases(Band a, Band b, Band q = {}) {
    if (q.dlow() > upper[0])
      return false;
    for (int u = 0; u < n / 2; u++) {
      auto [i, j] = xy[u];
      pass[u] = (a * i - b * j + q).dlow() <= upper[u];
    }
    return run([&](int u) {
      auto w = cols[u];
      return allowed[u] && pass[w[0] / 2] && pass[w[1] / 2] && pass[w[2] / 2];
    });
  }
  bool high(const Angles &x, int lam, Band a, Band b, int m, int scale,
            int num) {
    int g = max((a * m).dhigh(), (b * m).dhigh());
    if (m == 1)
      g = min(Q, g);
    int delta = max({a.dhigh(), b.dhigh(), (a + b).dhigh()});
    int gap = max({x.a.hi(), x.b.hi(), N - x.a.lo() - x.b.lo()});
    int step = N / scale;
    ck(N % scale == 0 && step % 2 == 0);
    // num quarters of a turn in the phase m*q
    int lo = (num * Q - (g + 1) / 2) / m;
    int hi = (num * Q + (g + 1) / 2 + m - 1) / m;
    if (m == 1)
      hi = min(hi, H);
    if (lo < 0)
      return true;
    if (!ok(max(0, lo - delta), cost((gap + 1) / 2), lam))
      return false;
    for (int j = 0; j < scale; j++) {
      Band t{j * step + step / 2, step / 2};
      if (!ok(lo, cost(t.dhigh()), lam))
        continue;
      setup(x, lam, t);
      for (int l = lo; l <= hi; l += step) {
        int r = (min(hi - l, step) + 1) / 2;
        if (phases(a, b, {l + r, r}))
          return true;
      }
    }
    return false;
  }
};
struct Check {
  int stop, rad;
  vector<Board> board, look;
  vector<I> samples;
  int lam = 0;
  Angles A;
  Band trialA, trialB;
  I calls = 0, leaves = 0, start = 0;
  Check(int s, int r) : stop(s), rad(r), samples(s + 2) {
    ck(stop <= 17 && rad >= 2 && rad <= 25);
    for (int j = 1; j <= rad; j++) {
      board.emplace_back(j);
      look.emplace_back(j);
    }
  }
  bool direct(Band a, Band b, int n) {
    ++calls;
    if (calls - start > 8000)
      return true; // keep an undecided box
    ++samples[n];
    int first = max(0, min(rad - 1, n / 2 - 1));
    int last = n == stop ? rad - 1 : min(rad - 1, n / 2 + 1);
    for (int i = 0; i <= last; i++) {
      if (i > 1 && i < first && i + 1 != first)
        continue;
      if (!board[i].phases(a, b))
        return false;
    }
    if (n >= 4 && !look[0].high(A, lam, a, b, 1, 16, 2))
      return false;
    if (n >= 5 && !look[1].high(A, lam, a, b, 1, 32, 2))
      return false;
    if (n >= 6 && !look[0].high(A, lam, a, b, 2, 16, 2))
      return false;
    if (n >= 7 && !look[1].high(A, lam, a, b, 1, 32, 1))
      return false;
    if (n == stop) {
      leaves++;
      for (int d : {3, 6, 9}) {
        if (d > rad)
          break;
        int count = d == 3 ? 64 : 128;
        auto &c = look[d - 1];
        for (auto [m, num] : {pair{1, 2}, pair{1, 1}, pair{2, 2}})
          if (!c.high(A, lam, a, b, m, count, num))
            return false;
      }
      trialA = a;
      trialB = b;
      return true;
    }
    for (int j : {-1, 1})
      for (int k : {-1, 1})
        if (direct(a.child(j), b.child(k), n + 1))
          return true;
    return false;
  }
  bool solve(const Angles &x, int l) {
    A = x;
    lam = l;
    start = calls;
    trialA = trialB = {-1, 0};
    if (l <= N * 3 / 200 + 2)
      return true;
    for (auto &c : board)
      c.setup(A, lam);
    return direct({Q, Q}, {H, H}, 1);
  }
};
} // namespace Orbit
