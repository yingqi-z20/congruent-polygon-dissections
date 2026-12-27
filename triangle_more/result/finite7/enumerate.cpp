// 以三个位平面保存模 7 多项式系数。每一层保存 64 个系数的一位。
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>
using namespace std;
using V = uint64_t;
struct poly {
  V a, b, c;
  void normalize() {
    V d = a & b & c;
    a ^= d;
    b ^= d;
    c ^= d;
  }
  void add(poly p) {
    V lo = a ^ p.a, o1 = a & p.a;
    V md = b ^ p.b ^ o1, o2 = (b & p.b) | ((b | p.b) & o1);
    V hi = c ^ p.c ^ o2, o3 = (c & p.c) | ((c | p.c) & o2);
    a = lo ^ o3;
    o1 = lo & o3;
    b = md ^ o1;
    c = hi ^ (md & o1);
    normalize();
  }
  void scale(int k) {
    if (k == 2 || k == 5) {
      auto tmp = a;
      a = c;
      c = b;
      b = tmp;
    }
    if (k == 4 || k == 3) {
      auto tmp = a;
      a = b;
      b = c;
      c = tmp;
    }
    if (k == 3 || k == 5 || k == 6) {
      V t = a | b | c;
      a ^= t;
      b ^= t;
      c ^= t;
    }
  }
  int lead() {
    V t = a | b | c;
    return t ? 63 - __builtin_clzll(t) : -1;
  }
  int val(int j) {
    return ((a >> j) & 1) + 2 * ((b >> j) & 1) + 4 * ((c >> j) & 1);
  }
  poly shl(int k) { return {a << k, b << k, c << k}; }
  poly shr(int k) { return {a >> k, b >> k, c >> k}; }
  poly mask(V k) { return {a & k, b & k, c & k}; }
  int gcd(int q) {
    assert(q <= 63);
    poly x{V(1) << q, 1, 1}, y = *this;
    int X = q, Y = y.lead();
    int inv[7] = {0, 6, 3, 2, 5, 4, 1};
    while (Y > 0) {
      poly z = y;
      z.scale(inv[z.val(Y)]);
      do {
        poly p = z.shl(X - Y);
        p.scale(x.val(X));
        x.add(p);
        X = x.lead();
      } while (X >= Y);
      swap(x, y);
      swap(X, Y);
    }
    return Y < 0 ? X : 0;
  }
};
struct checker {
  int q, e, r[7], s[7], x[7], phi, prev[7], gl = 0;
  long long total = 0, good = 0;

  vector<int> units;
  // A 在三种三次单位根处的取值，分别给出三个 q 阶循环卷积。
  int run() {
    poly B = {}, C = {}, D = {};
    for (int i = 0; i < 7; i++) {
      V t = V(1) << x[i];
      B.add({t, 0, 0});
      if (r[i] == 0) {
        C.add({t, 0, 0});
        D.add({t, 0, 0});
      }
      if (r[i] == 1) {
        C.add({0, t, 0});
        D.add({0, 0, t});
      }
      if (r[i] == 2) {
        C.add({0, 0, t});
        D.add({0, t, 0});
      }
    }
    int k = B.gcd(q) + C.gcd(q) + D.gcd(q);
    if (k < phi)
      return 0;
    if (k < 2 * phi) {
      poly Y = B.mask((V(1) << e) - 1);
      Y.add(B.shr(e));
      if (B.gcd(q) > Y.gcd(e))
        return 0;
    }
    return k;
  }
  // 固定已选位置后，下一位置只保留稳定子群轨道的最小元。
  void enumerate(int i, const vector<int> &stab) {
    if (i == 7) {
      if (gcd(gl, q) > 1)
        return;
      ++total;
      int k = run();
      if (!k)
        return;
      ++good;
      printf("%d %d", q, k);
      for (auto v : r)
        printf(" %d", v);
      for (auto v : x)
        printf(" %d", v);
      puts("");
      return;
    }
    int g = gl;
    vector<int> st;
    for (int a = (prev[i] < 0 ? s[i] : x[prev[i]]); a < q; a += 2) {
      bool ok = true;
      st.clear();
      for (int u : stab) {
        int y = (u * a) % q;
        if (y < a) {
          ok = false;
          break;
        }
        if (y == a)
          st.push_back(u);
      }
      if (!ok)
        continue;
      x[i] = a;
      gl = gcd(g, a);
      enumerate(i + 1, st);
    }
    gl = g;
  }
  void patterns(int p, int t) {
    vector<pair<int, int>> a;
    if (p == -1)
      a = {{0, 1}, {0, 1}, {1, 1}, {1, 1}, {2, 1}};
    else
      a = {{2, 0}, {p, 0}, {p, 1}, {t, 0}, {t, 1}};
    sort(a.begin(), a.end());
    r[0] = x[0] = x[1] = 0;
    r[1] = 1;
    for (int i = 2; i < 7; i++) {
      r[i] = a[i - 2].first;
      s[i] = a[i - 2].second;
      prev[i] = (i >= 3 && r[i] == r[i - 1] && s[i] == s[i - 1]) ? i - 1 : -1;
    }
    gl = 0;
    enumerate(2, units);
  }
  checker(int z) : q(z), e(z / 2) {
    for (int i = 1; i < q; i++)
      if (gcd(i, q) == 1)
        units.push_back(i);
    phi = units.size();
    auto start = chrono::steady_clock::now();
    for (int p = 0; p < 3; p++)
      for (int t = p; t < 3; t++)
        patterns(p, t);
    patterns(-1, -1);
    fprintf(
        stderr, "%2d %12lld %10lld t=%0.3f\n", q, total, good,
        chrono::duration<double>(chrono::steady_clock::now() - start).count());
    fflush(stdout);
  }
};
int main(int argc, char **argv) {
  int lo = 4, hi = 62;
  if (argc == 3) {
    lo = atoi(argv[1]);
    hi = atoi(argv[2]);
  }
  assert(lo >= 4 && hi <= 62 && lo % 2 == 0 && hi % 2 == 0);
  for (int q = lo; q <= hi; q += 2)
    if (q % 3)
      checker{q};
}
