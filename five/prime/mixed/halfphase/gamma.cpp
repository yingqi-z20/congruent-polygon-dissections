#include "trig.hpp"
#include <map>
#include <sstream>
#include <tuple>
#include <vector>
using namespace fixed;
namespace integral {
constexpr int Q = 1 << 16;
constexpr I L = 1LL << 32, D0 = 1000000000;
I trig[Q], fine[Q];
constexpr I err = 30000, one = F;
void init() {
  for (I j = 0; j < Q; j++) {
    fine[j] = cs(j * (F / Q));
    trig[j] = fine[j] / (F / L);
  }
}
struct Weight {
  int a, b, z, s, den, k, t, n, m, lo, hi;
  I c[N + 1], h[N + 1];
  I left, right;
  bool read() {
    if (!(cin >> a))
      return false;
    check(bool(cin >> b >> z >> s >> den >> k >> t >> n >> m >> lo >> hi));
    check(lo >= -134 && lo < hi && hi <= 134);
    check(64 <= den && den <= Q / 2 && Q % (2 * den) == 0 && 3200 <= k &&
          k <= 1 << 24);
    check(0 <= a && a < den && 0 <= b && b < den && 0 <= z && z < den &&
          abs(s) == 1);
    check(t >= 1 && t <= 40 && n > 0 && n <= N && 128 <= m && m <= Q &&
          Q % m == 0);
    I norm = 0;
    for (I *v : {c, h})
      for (int j = 1; j <= n; j++) {
        check(bool(cin >> v[j]) && -D0 <= v[j] && v[j] <= D0);
        norm += abs(v[j]);
      }
    check(norm <= D0 + 1000);
    return true;
  }
  void penalties() {
    I w = 2 * P + 2;
    I mt = ceilDiv(w, m), md = ceilDiv(w, den);
    I tg = ceilDiv((hi - lo) * (2 * P + 2), Q);
    I rel = posUp(ceilDiv(t * (mt + (md + 1) / 2), 4));
    I ext = posUp(ceilDiv(Z(t) * 223 * F, 400LL * k)) - F;
    Z prefix = 0, suffix = 0;
    for (I i = 1; i <= n; i++) {
      I inner = ceilDiv(Z(i * i) * (3 * square(mt) + 2 * square(md)), 8);
      I outer = ceilDiv(Z(square(mt) + square(md) / 4 + 1) *
                            ((4 * i + t) * (4 * i + t) + 4 * t),
                        128);
      prefix += Z(inner) * (abs(c[i]) + abs(h[i])) + Z(3 * ext) * abs(c[i]);
      suffix += Z(up(outer, rel) + ceilDiv(i * i * square(tg), 8)) * abs(c[i]);
    }
    left = ceilDiv(prefix, D0 * (F / L)) + 12;
    right = ceilDiv(suffix, D0 * (F / L)) + 4;
  }
  I atom(int j, bool even) {
    I v = 0;
    for (int i = 1; i <= n; i++) {
      v += trig[(i * j) & (Q - 1)] * c[i];
      if (!even)
        v += trig[(Q / 4 - i * j) & (Q - 1)] * h[i];
    }
    return v / D0;
  }
  Z scale(I v, I x) {
    I e = negExp(x);
    return Z(v) * (v >= 0 ? e - err : e + err);
  }
  bool verify() {
    penalties();
    I T = t * (F / 4);
    int d = Q / den;
    for (int j = 0; j < Q; j += Q / m) {
      I A = atom(-j, false) - left;
      A += min(atom(j + d * a, false), atom(j + d * (a + 1), false));
      A += min(atom(j - d * b, false), atom(j - d * (b + 1), false));
      Z val = scale(A, T);
      for (int u : {z, z + 1}) {
        int y = j - u * (d / 2);
        I cost = T - t * fine[y & (Q - 1)] / 4;
        I r = min(atom(y + s * (Q / 4 + lo), true),
                  atom(y + s * (Q / 4 + hi), true)) -
              right;
        if (val + 2 * scale(r, cost) <= 0)
          return false;
      }
    }
    return true;
  }
};
} // namespace integral
int main(int argc, char **argv) {
  using namespace integral;
  init();
  int n = 0, ok = 0;
  Weight w;
  while (w.read()) {
    n++;
    if (w.verify()) {
      if (argc == 1)
        cout << w.a << " " << w.b << " " << w.z << " " << w.s << " " << w.den
             << " " << w.k << " " << w.lo << " " << w.hi << "\n";
      ok++;
    } else if (argc == 2)
      cerr << "failed " << n << "\n";
  }
  check(cin.eof());
  cerr << "records " << n << " valid " << ok << " invalid " << n - ok << "\n";
  return ok < n;
}
