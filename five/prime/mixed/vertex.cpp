// Real exponential weights at the vertex normals. See 顶点方向权重.md.
// Reuse the 48-bit elementary functions without changing the circle test.
#define FINITE_LIBRARY
#include "finite.cpp"
#include <sstream>
#include <vector>

namespace vertex {
using namespace fixed;
constexpr I Q = F / S;
I high(I x) { return x > 0 ? posUp(x) : negExp(-x) + 10000; }
I low(I x) {
  if (x <= 0)
    return max<I>(0, negExp(-x) - 10000);
  check(x <= 2 * F);
  return I(Z(F) * F / (negExp(x) + 10000));
}
I solve(const I *row) {
  I p = row[0], a = row[1], b = row[2], t = row[3], ell = row[4], e = row[5];
  check(29 <= p && p <= 8191 && p % 2 && a >= 0 && b >= 0 && a < p && b < p);
  check(-p <= ell && ell <= p && -p <= t && t <= p && (ell - t) % 2 == 0 &&
        (e == 0 || e == 1));
  for (int i = 6; i < 9; ++i)
    check(row[i] >= 0 && row[i] <= S / 256);
  for (int i = 9; i < 13; ++i)
    check(-S <= row[i] && row[i] <= S);
  I da = row[6] * Q, db = row[7] * Q, dt = row[8] * Q;
  I l = row[9] * Q, r = row[10] * Q, u = row[11] * Q, v = row[12] * Q;
  check(0 <= l && l <= r && u <= v && u >= -F / 3 && v <= F / 3);
  check(1 <= row[13] && row[13] <= 128);
  I T = row[13] * (F / 4), norm = 0;
  vector<I> c(p), g(p), weight(p);
  auto angle = [p](I j) { return I(Z(j) * F / (2 * p)); };
  I rhs[2] = {}, cost = 0;
  for (int j = 0; j < p; ++j) {
    I w = row[14 + j];
    check(-D <= w && w <= D);
    norm += abs(w);
    check(norm <= 100010000);
    weight[j] = I(Z(w) * F / D);
    c[j] = cs(angle(2 * j + e));
    for (int k = 0; k < 2; ++k) {
      I x = -mul(T, mul(c[j], k ? r : l));
      I y = weight[j] >= 0 ? high(x + 10000) : low(x - 10000);
      rhs[k] += mul(y, weight[j]) + 1;
    }
    g[j] = high(max(-mul(T, mul(c[j], l)), -mul(T, mul(c[j], r))) + 10000);
    if (weight[j] < 0) {
      I w2 = square(up(up(T, r - l), abs(c[j]) + 256));
      cost += up(-weight[j], up((w2 + 7) / 8, g[j]));
    }
  }
  auto index = [p](I i) { return int((i % p + p) % p); };
  for (int k = 0; k < p; ++k) {
    int q = index(k + (ell - t) / 2);
    int j[5] = {index(k + a), index(k - b), index(-k - e), q, index(-q - e)};
    I theta = angle(2 * q + e - ell);
    I x = cs(theta), y = sn(theta);
    I dl =
        x + min(mul(y, u), mul(y, v)) - max(mul(c[q], l), mul(c[q], r)) - 1024;
    I dr =
        x + max(mul(y, u), mul(y, v)) - min(mul(c[q], l), mul(c[q], r)) + 1024;
    int m = dl + dr > 0 ? 3 : 2;
    I col = 0;
    for (int i = 0; i < 5; ++i) {
      I z = weight[j[i]];
      if (!z)
        continue;
      I f = i == 0 ? da : i == 1 ? db : i == 2 ? 0 : dt;
      if (m == 3)
        f = i >= 3 ? 0 : f + dt;
      I loss = ceilDiv(Z(21) * f, 10);
      bool yy = m == 2 && i < 3;
      I shift =
          m == 3 ? ceilDiv(Z(235) * f, 1000) : ceilDiv(Z(22) * up(r, f), 100);
      I beta =
          yy ? 0 : ceilDiv(Z(102) * up(r + ceilDiv(Z(106) * F, 100), f), 100);
      I lo = -shift - beta, hi = shift;
      if (m == 3 && i < 3) {
        lo -= dr;
        hi -= dl;
      }
      if (m == 2 && i >= 3) {
        lo += dl;
        hi += dr;
      }
      I factor = z > 0 ? low(mul(T, lo) - 1) : high(mul(T, hi) + 1);
      col += mul(z, factor) - 1;
      I penalty = yy && z > 0 ? g[j[i]] : up(factor, g[j[m]]);
      cost += up(abs(z), up(penalty, loss));
    }
    // Allow residuals after rounding. The reference mass is at most g.
    if (col < 0)
      cost += up(-col, g[j[m]]);
  }
  return -max(rhs[0], rhs[1]) - cost;
}
} // namespace vertex

#ifdef VERTEX_LIBRARY
extern "C" int64_t vertex_gap(const int64_t *line) {
  try {
    return vertex::solve(line);
  } catch (...) {
    return -fixed::F;
  }
}
#else
int main() {
  using namespace fixed;
  I n = 0, cols = 0, least = F;
  string line;
  while (getline(cin, line)) {
    istringstream in(line);
    I p = 0;
    check(bool(in >> p) && 29 <= p && p <= 8191);
    vector<I> v(14 + p);
    v[0] = p;
    for (int i = 1; i < 14 + p; ++i)
      check(bool(in >> v[i]));
    in >> ws;
    check(in.eof());
    I gap = vertex::solve(v.data());
    if (gap <= 0)
      cerr << "record " << n + 1 << " gap " << gap << endl;
    check(gap > 0);
    least = min(least, gap);
    ++n;
    cols += p;
  }
  check(n > 0 && !cin.bad());
  cout << "vertex certificates " << n << " columns " << cols
       << " minimum gap (1/2^48) " << least << "\n";
}
#endif
