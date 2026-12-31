#pragma once
#include "orbit.hpp"
namespace Orbit {
inline int floorN(I x) { return x >= 0 ? x / N : -((-x + N - 1) / N); }
inline int ceilN(I x) { return -floorN(-x); }
// Phase ranges in the coordinates of the positive column.
// Missing all positions is never inferred from a search limit.

struct Span {
  int l = 1, r = 0;
  bool empty() const { return l > r; }
  void unite(Span b) {
    if (b.empty())
      return;
    if (empty())
      *this = b;
    else
      l = min(l, b.l), r = max(r, b.r);
  }
  Span cut(Span a) const { return {max(l, a.l), min(r, a.r)}; }
  Span flip() const { return {-r, -l}; }
  Span in(Span a, Band b) const {
    if (empty() || a.empty())
      return {};
    // inner value = outer value + b
    int u = a.l - b.hi(), v = a.r - b.lo();
    if (v - u >= N)
      return *this;
    int p = ceilN(l - v), q = floorN(r - u);
    if (q < p)
      return {};
    return {max(l, u + p * N), min(r, v + q * N)};
  }
  bool operator==(Span a) const {
    return (l == a.l && r == a.r) || (empty() && a.empty());
  }
};
struct Spans {
  struct Jump {
    int j, k, n;
    Jump() {}
    Jump(int m, Band t) : n(m) {
      j = floorN(I(t.lo()) * m);
      k = ceilN(I(t.hi()) * m) - j;
      j = (j % m + m) % m;
      ck(k <= m);
    }
    int plus(int h) const {
      h += j;
      return h >= n ? h - n : h;
    }
    Span operator()(const Span *list, int h, bool rev = false) const {
      h = plus(h);
      Span a;
      for (int y = 0; y <= k; y++) {
        a.unite(list[rev ? n - 1 - h : h]);
        if (++h == n)
          h = 0;
      }
      return rev ? a.flip() : a;
    }
  };
  Angles X;
  int n;
  Jump ap, an, bp, bn, ab, da, db;
  vector<Span> L0, L1, P, cap;
  void setup(int count, Angles u, int lam) {
    n = count;
    X = u;
    ap = Jump(n, X.a);
    an = Jump(n, X.a * (-1));
    bp = Jump(n, X.b);
    bn = Jump(n, X.b * (-1));
    ab = Jump(n, X.a - X.b);
    da = Jump(n, X.a * 2);
    db = Jump(n, X.b * (-2));
    P.resize(n);
    L0.resize(n);
    L1.resize(n);
    cap.resize(n);
    auto lim = [&](Band t) -> Span {
      int f = min(H, 1 + limit(cost(t.dhigh()), lam));
      return {-f, f};
    };
    for (int j = 0; j < n; j++) {
      int l = I(j) * N / n, h = (I(j + 1) * N + n - 1) / n;
      Band t = {l + (h - l + 1) / 2, (h - l + 1) / 2};
      Band z = t * 2 - u.z;
      int m = abs(((z.x + N) & (2 * N - 1)) - N);
      cap[j] = (m + z.r + 2 * column >= H) ? lim(t - u.b) : Span{};
      L0[j] = lim(t);
      L1[j] = lim(t + u.a);
    }
  }
  int k, limit_step = 192, why;
  bool run(Band a, Band b, int mode = 1) {
    Band ab0 = a + b;
    Span *p = P.data();
    for (int u = 0; u < n; u++)
      p[u] = cap[u].in(L0[u], b).in(L1[u], ab0);
    auto root = [&]() {
      Span z = {0, 0};
      return !z.in(p[0], b * (-1)).empty() ||
             !z.in(an(p, 0), ab0 * (-1)).empty() || !z.in(bp(p, 0), {}).empty();
    };
    why = 0;
    if (!root())
      return false;
    for (k = 0; k < limit_step; k++) {
      bool changed = false;
      for (int w = 0; w < n; w++) {
        int u = k & 1 ? w : n - w - 1;
        Span r = p[u];
        if (r.empty())
          continue;
        Span j = r.in(p[n - 1 - u].flip(), b * 2);
        if (!(j == r)) {
          j.unite(r.in(an(p, u), a * (-1)));
          j.unite(r.in(bp(p, u), b));
        }
        if (!j.empty()) {
          Span v = j.in(ab(p, u, true), ab0);
          if (!(v == j)) {
            Span d = j.in(da(p, u, true), ab0 * 2),
                 e = j.in(db(p, u, true), {});
            v.unite(d.cut(e));
            if (!d.empty())
              v.unite(d.in(bn(p, u), b * (-1)));
            if (!e.empty())
              v.unite(e.in(ap(p, u), a));
          }
          j = v;
        }
        if (!(r == j)) {
          p[u] = j;
          changed = true;
        }
      }
      if (!root())
        return false;
      if (!changed)
        break;
    }
    why = 1;
    if (!mode)
      return true;
    Span whole;
    for (auto v : P)
      whole.unite(v);
    if (whole.empty())
      return false;
    for (int t = 1; t <= 2; t++) {
      int v0 = max((a * t).dhigh(), (b * t).dhigh());
      if (t == 1)
        v0 = min(v0, Q);
      int ed = H - (v0 + 1) / 2;
      bool possible = false;
      for (Band d : {Band{}, b, ab0}) {
        Band x{whole.l + (whole.r - whole.l + 1) / 2,
               (whole.r - whole.l + 1) / 2};
        if (((x + d) * t).dhigh() >= ed) {
          possible = true;
          break;
        }
      }
      if (!possible)
        return false;
    }
    why = 2;
    return true;
  }
};

// Enclose the distance of a multiple of the phase to the origin.

struct Range {
  struct Jump {
    int f, k;
    void set(Band t, int m) {
      int u = floorN(I(t.lo()) * m);
      k = ceilN(I(t.hi()) * m) - u;
      f = (u % m + m) % m;
      ck(k <= m);
    }
    int operator()(const int *V, int h, int m, int r) const {
      h += f;
      if (h >= m)
        h -= m;
      int w = V[h];
      for (int j = 1; j <= k; j++) {
        if (++h == m)
          h = 0;
        w = max(w, V[h]);
      }
      return w < 0 ? -1 : min(H, w + r);
    }
  };
  Jump ap, an, bn, bp;
  vector<int> cap, col, L, P, t0;
  Angles X;
  int n;
  void setup(int count, Angles u, int lam) {
    X = u;
    n = count;
    cap.resize(n);
    col.resize(n);
    L.resize(n);
    P.resize(n);
    t0.resize(n);
    ap.set(u.a, n);
    an.set(u.a * (-1), n);
    bn.set(u.b * (-1), n);
    bp.set(u.b, n);
    for (int j = 0; j < n; j++) {
      int l = (I(j) * N) / n, h = (I(j + 1) * N + n - 1) / n;
      Band t = {l + (h - l + 1) / 2, (h - l + 1) / 2};
      cap[j] = min(H, 1 + limit(cost(t.dhigh()), lam));
      t0[j] = t.dhigh();
      Band z = t * 2 - X.z;
      int m = abs(((z.x + N) & (2 * N - 1)) - N);
      col[j] = (m + z.r + 2 * column >= H) ? 1 : 0;
    }
  }
  int k, maxv;
  bool run(Band a, Band b, int m = 2, int add = 0, int iter = 100) {
    Band x = a * m + X.a * add, y = b * m + X.b * add;
    int A = x.dhigh(), B = y.dhigh();
    if (add && (x - y).dlow() == 0)
      return true;
    int gap = max(A, B);
    if (!add && m == 1)
      gap = min(gap, Q);
    int e = H - (gap + 1) / 2;
    for (int j = 0; j < n; j++) {
      L[j] = min(H, cap[j] * abs(m) + t0[j] * abs(add));
      P[j] = col[j] ? L[j] : -1;
    }
    int dn = n - 1;
    for (k = 0; k < iter; k++) {
      bool change = false;
      for (int j = 0; j < n; j++)
        if (P[j] >= 0)
          P[j] = min({L[j], ap(L.data(), j, n, A), bn(L.data(), j, n, B)});
      maxv = -1;
      for (int j = 0; j < (n + 1) / 2; j++) {
        int p = dn - j;
        int val = min(
            {L[j], max({P[p], an(P.data(), j, n, A), bp(P.data(), j, n, B)}),
             max({P[j], an(P.data(), p, n, A), bp(P.data(), p, n, B)})});
        change |= val < L[j] || val < L[p];
        L[j] = L[p] = val;
        maxv = max(maxv, val);
      }
      if (maxv < e || L[0] < 0)
        return false;
      if (!change)
        break;
    }
    return true;
  }
};

} // namespace Orbit
