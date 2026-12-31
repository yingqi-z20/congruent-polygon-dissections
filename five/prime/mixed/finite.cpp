// Full-circle positivity certificates for a mixed five-piece configuration.
// See 有限角权重.md. A verifier uses integer operations only.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
using namespace std;

namespace fixed {
using I = int64_t;
using Z = __int128_t;
constexpr I F = I(1) << 48, P = 884279719003555LL, S = I(1) << 20,
            D = 100000000;
constexpr int N = 48;
void check(bool ok) {
  if (!ok)
    throw runtime_error("invalid finite-angle record");
}
I mul(I a, I b) { return I(Z(a) * b / F); }
I ceilDiv(Z a, I b) {
  check(a >= 0 && b > 0 && a < Z(1LL << 61) * b);
  return I((a + b - 1) / b);
}
I up(I a, I b) { return ceilDiv(Z(a) * b, F); }
I square(I a) { return up(a, a); }
// Angles measured in turns, with denominator F.
I cs(I angle) {
  I a = abs(angle % F);
  if (a > F / 2)
    a = F - a;
  bool neg = a > F / 4;
  if (neg)
    a = F / 2 - a;
  I r = mul(2 * P, a), z = mul(r, r), s = F, x = F;
  for (int i = 1; i <= 15; i++) {
    x = -mul(x, z) / ((2 * i - 1) * 2 * i);
    s += x;
  }
  return (neg ? -1 : 1) * clamp<I>(s, 0, F);
}
I sn(I a) { return cs(F / 4 - a); }
I negExp(I a) {
  check(0 <= a && a <= 48 * F);
  I x = a / 128, s = F, q = F;
  for (int j = 1; j <= 16; j++) {
    q = -mul(q, x) / j;
    s += q;
  }
  s = clamp<I>(s, 0, F);
  for (int j = 0; j < 7; j++)
    s = mul(s, s);
  return s;
}
I posUp(I x) {
  check(0 <= x && x <= 2 * F);
  I v = negExp(x) - 10000;
  return ceilDiv(Z(F) * F, v);
}
struct Atom {
  I ca, si, w, odd;
};
struct Dual {
  I p, ell, lo[5], hi[5], T, m;
  int n;
  I c[N + 1], s[N + 1], h[N + 1];
  I err[4]{}, extra[4]{}, pen[4]{};
  I turn(I a) const { return I(Z(a) * F / (S * p)); }
  I width(int i) const { return hi[i] - lo[i]; }
  void prepare(const I *data) {
    p = data[0];
    ell = data[1];
    check(p >= 11 && p <= 1000000 && -2 * p <= ell && ell <= 2 * p);
    for (int j = 0; j < 5; ++j) {
      I l = data[2 * j + 2], r = data[2 * j + 3];
      if (j < 3)
        check(l >= -S * p && r <= S * p && l <= r);
      else if (j == 3)
        check(0 <= l && l <= r && r <= S);
      else
        check(l >= -S / 2 && r <= S / 2 && l <= r);
      lo[j] = l;
      hi[j] = r;
    }
    check(1 <= data[12] && data[12] <= N && 1 <= data[13] && data[13] <= 64);
    n = int(data[12]);
    T = data[13] * (F / 4);
    m = data[14];
    check(m >= 32 && m <= 65536);
    I norm = 0;
    for (int j = 1; j <= n; j++) {
      I *row[] = {&c[j], &s[j], &h[j]};
      for (int k = 0; k < 3; k++) {
        I q = data[15 + k * n + j - 1];
        check(-D <= q && q <= D);
        if (!k && !(j % p))
          check(!q);
        norm += abs(q);
        *row[k] = I(Z(q) * F / D);
      }
    }
    check(norm > 0 && norm <= D + 10000);
    I dt = ceilDiv(2 * (P + 1), m), dq = width(3) * (F / S),
      dy = width(4) * (F / S);
    I d0 = mul(T, hi[3] * (F / S));
    I d1 = up(T, (S - lo[3] + max(abs(lo[4]), abs(hi[4]))) * (F / S));
    for (int k = 0; k < 4; ++k) {
      I da =
          k == 2 ? 0 : ceilDiv(Z(2) * (P + 1) * width(k == 3 ? 2 : k), p * S);
      I d = k == 3 ? d1 : d0;
      I w = square(dt) + square(da);
      I ee = posUp(up(d, da + dt));
      for (int j = 1; j <= n; j++) {
        I a = abs(c[j]) + 1 + (k == 3 ? 0 : abs(s[j]) + 1);
        I B = up(a, square(d + j * F) + d);
        err[k] += ceilDiv(up(up(B, w), ee), 8);
        if (k != 3)
          extra[k] += ceilDiv(up(abs(h[j]) + 1, up(square(j * F), w)), 8);
      }
      // The exponent is affine in q and y. Only positive coefficients
      // require a further interpolation penalty.
      I u = up(T, dq), v = k == 3 ? up(T, dy) : 0;
      pen[k] = ceilDiv(up(square(u) + square(v), posUp(u + v)), 8);
      check(err[k] <= F && extra[k] <= F && pen[k] <= F);
    }
  }
  Atom evaluate(I theta, int k) const {
    I a = cs(theta), b = sn(theta), x = F, y = 0, t = 0, u = 0;
    for (int j = 1; j <= n; j++) {
      I z = mul(x, a) - mul(y, b);
      y = mul(x, b) + mul(y, a);
      x = z;
      t += mul(c[j], x) + mul(s[j], y);
      u += mul(h[j], y);
    }
    t -= err[k];
    u -= extra[k];
    if (t > 0)
      t -= up(pen[k], t);
    return {a, b, t, u};
  }
  // In the external pair the sine coefficients cancel.
  I external(I theta) const {
    I a = cs(theta), x = F, y = a, t = mul(c[1], a);
    for (int j = 2; j <= n; j++) {
      I z = mul(2 * a, y) - x;
      x = y;
      y = z;
      t += mul(c[j], z);
    }
    t -= err[3];
    if (t > 0)
      t -= up(pen[3], t);
    return t;
  }
  I gap(I theta) const {
    Atom tab[3][2]{}, ext[2]{};
    tab[2][0] = evaluate(-theta, 2);
    for (int l = 0; l < 2; l++) {
      auto &v = l ? hi : lo;
      tab[0][l] = evaluate(theta + turn(v[0]), 0);
      tab[1][l] = evaluate(theta - turn(v[1]), 1);
      I x = theta - turn(v[2]);
      ext[l] = {cs(x), sn(x), external(x + turn(ell * S / 2)), 0};
    }
    I best = 20 * F;
    for (I q : {lo[3], hi[3]}) {
      I a[3][2]{}, peak = 0;
      for (int k = 0; k < 3; k++)
        for (int l = 0; l < (k == 2 ? 1 : 2); l++) {
          a[k][l] = mul(mul(T, q * (F / S)), tab[k][l].ca);
          peak = max(peak, a[k][l]);
        }
      for (I y : {lo[4], hi[4]}) {
        I b[2], mx = peak;
        for (int l = 0; l < 2; l++) {
          b[l] = mul(T, mul((S - q) * (F / S), ext[l].ca) +
                            mul(y * (F / S), ext[l].si));
          mx = max(mx, b[l]);
        }
        I aux = negExp(mx), r = 0;
        for (int k = 0; k < 3; k++) {
          I low = 10 * F;
          for (int l = 0; l < (k == 2 ? 1 : 2); l++) {
            auto &w = tab[k][l];
            low = min(low, mul(negExp(mx - a[k][l]), w.w) + mul(aux, w.odd));
          }
          r += low;
        }
        I e = 10 * F;
        for (int l = 0; l < 2; l++)
          e = min(e, mul(negExp(mx - b[l]), ext[l].w));
        best = min(best, r + 2 * e);
      }
    }
    return best;
  }
  I test(I threshold = F / 10000000) const {
    I res = 40 * F;
    for (I j = 0; j < m; j++) {
      res = min(res, gap(I(Z(F) * j / m)));
      if (res <= threshold)
        return res;
    }
    return res;
  }
};
} // namespace fixed
#ifdef FINITE_LIBRARY
extern "C" int64_t weight_gap(const int64_t *line) {
  try {
    fixed::Dual z;
    z.prepare(line);
    return z.test();
  } catch (...) {
    return -fixed::F;
  }
}
#else
int main() {
  using namespace fixed;
  I data[15 + 3 * N], lines = 0, low = 40 * F, visits = 0, top = 0;
  while (cin >> ws && !cin.eof()) {
    for (int i = 0; i < 15; i++)
      check(bool(cin >> data[i]));
    check(data[12] > 0 && data[12] <= N);
    for (int i = 0; i < 3 * data[12]; ++i)
      check(bool(cin >> data[i + 15]));
    Dual z;
    z.prepare(data);
    I value = z.test();
    ++lines;
    if (value <= F / 10000000)
      cerr << "failed on record " << lines << " gap " << value << "\n";
    check(value > F / 10000000);
    low = min(low, value);
    top = max<I>(top, z.n);
    visits += z.m;
  }
  check(lines > 0);
  cout << "polynomials " << lines << " highest harmonic " << top
       << " grid points " << visits << " minimum scaled gap (1/2^48) " << low
       << "\n";
}
#endif
