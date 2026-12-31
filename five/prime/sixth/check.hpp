#pragma once
#include "trial.hpp"
#include <climits>
#include <cstdint>
#include <deque>
#include <iostream>
#include <memory>
using I = long long;
using Z = __int128;
constexpr I H = I(1) << 23, U = I(1) << 26;
constexpr int E = 0, A = 1, B = 2, V = 3, L = 4, F = 5;
struct Box {
  array<I, 6> m{}, w{};
  I low(int k) const { return m[k] - w[k]; }
  I high(int k) const { return m[k] + w[k]; }
  I bound(int k) const { return abs(m[k]) + w[k]; }
  double at(int k) const { return double(m[k]) / H; }
};
void require(bool v) {
  if (!v)
    abort();
}
I modulo(I a, I n = 6 * H) {
  I s = a % n;
  return s < 0 ? s + n : s;
}
I cosine(I j) {
  j = modulo(j);
  if (j > 3 * H)
    j = 6 * H - j;
  if (j > 3 * H / 2)
    return -cosine(3 * H - j);
  constexpr I M = I(1) << 40;
  I x = I(Z(3141592653589793LL) * j * M / (Z(3000000000000000LL) * H));
  I y = I(Z(x) * x / M), s = M, c = M;
  for (int k = 1; k <= 10; k++) {
    c = I(Z(c) * y / (Z(M) * (2 * k - 1) * (2 * k)));
    s += (k % 2 ? -c : c);
  }
  return s / (M / U);
}
struct Verify {
  struct State {
    int q[6], l[3], t[3], flip[3];
  };
  vector<State> val;
  Verify(int beta) {
    require(unsigned(beta) <= 2);
    for (int x = 0; x < 64; x++)
      for (int y = 0; y < 64; y++) {
        State s{};
        for (int j = 0; j < 6; j++)
          s.q[j] = x >> j & 1;
        int b = s.q[0] + s.q[1] + s.q[2];
        if (b > 1 || b != s.q[3] + s.q[4] + s.q[5])
          continue;
        bool ok = true;
        for (int j = 0; j < 3; j++) {
          int q = s.q[j] + 2 * s.q[j + 3],
              t = (y >> j & 1) + 2 * (y >> (j + 3) & 1);
          int l = s.l[j] = b - s.q[j] + (t & 1);
          if (l > 1 || l != b - s.q[j + 3] + t / 2) {
            ok = false;
            break;
          }
          auto mask = [](int p, int u) {
            if (!p && !u)
              return 1;
            if (!p && u == 3)
              return 2;
            if (p == 3 && !u)
              return 4;
            if (p == 3 && u == 3)
              return 8;
            if (p == u && p == 1)
              return 16;
            if (p == u && p == 2)
              return 32;
            abort();
          };
          auto swap2 = [](int v) { return v / 2 + 2 * (v & 1); };
          s.t[j] = mask(q, t);
          s.flip[j] = (beta != 1 ? mask(t, q) : 0) |
                      (beta != 0 ? mask(swap2(t), swap2(q)) : 0);
        }
        if (ok)
          val.push_back(s);
      }
    require(val.size() == 20);
  }
  struct Data {
    Mask f = all;
    int p[3] = {3, 3, 3};
  };
  int project(const Data &d, int back) const {
    int z = 0;
    for (auto &s : val) {
      bool ok = true;
      int cand = 1;
      for (int j = 0; j < 6; j++)
        if (!(d.f[j] >> s.q[j] & 1))
          ok = false;
      if (!ok)
        continue;
      if (back >= 0 && back < 6)
        cand = 1 << s.q[back];
      for (int j = 0; j < 3; j++) {
        if (!(s.t[j] & d.f[12 + j])) {
          ok = false;
          break;
        }
        int got = 0;
        for (int u = 0; u <= 1; u++)
          for (int v = 0; v <= 1; v++) {
            if (!(d.f[j + 6] >> u & 1) || !(d.f[j + 9] >> v & 1))
              continue;
            if (!(d.p[j] >> (s.l[j] + u + v) & 1))
              continue;
            got |= back == 6 + j ? 1 << u : back == 9 + j ? 1 << v : 1;
          }
        if (!got) {
          ok = false;
          break;
        }
        if (back == 6 + j || back == 9 + j)
          cand = got;
        if (back == 12 + j)
          cand = s.flip[j];
      }
      if (ok)
        z |= cand;
    }
    return z;
  }
  bool excluded(const Tree &t) const {
    map<Word, Data> tree;
    for (auto s : t) {
      require(unsigned(s.k) < 3 && unsigned(s.val) < 2);
      require(s.code < (Word(1) << (4 * Dmax)));
      tree[s.code].p[s.k] &= 1 << s.val;
      for (Word x = s.code; x; x >>= 4) {
        require(x % 16 != 0);
        tree[x >> 4];
      }
    }
    for (auto it = tree.rbegin(); it != tree.rend(); ++it) {
      Word x = it->first;
      int e = int(x % 16) - 1;
      int z = project(it->second, x ? rev(e) : -1);
      if (!z)
        return true;
      if (x)
        tree.at(x / 16).f[e] &= z;
    }
    return false;
  }
};
struct Trig {
  I base, v;
  I c[2 * Dmax + 1][3], s[2 * Dmax + 1][3];
  bool has[2 * Dmax + 1]{};
  Trig(I b, I r) : base(modulo(b)), v(modulo(r)) {}
  pair<I, I> get(int i, int j) {
    require(abs(i) <= Dmax && 0 <= j && j < 6);
    int h = i + Dmax;
    if (!has[h]) {
      has[h] = true;
      for (int k = 0; k < 3; k++) {
        I t = base + i * v + k * H;
        c[h][k] = cosine(t);
        s[h][k] = cosine(t - 3 * H / 2);
      }
    }
    int a = j >= 3 ? -1 : 1;
    return {a * c[h][j % 3], a * s[h][j % 3]};
  }
};
struct Axis {
  I g[4] = {}, d[4] = {};
  I eval(const Box &b, I dv, I &radius) const {
    I m = g[3] * H, dr = d[3] * H;
    I w = 0, pr = 0;
    for (int k = 0; k < 3; k++) {
      m += g[k] * b.m[k];
      dr += d[k] * b.m[k];
      w += abs(g[k]) * b.w[k];
      pr += abs(d[k]) * b.w[k];
    }
    radius = w + (dv ? I((Z(abs(dr) + pr) * dv + H - 1) / H) : 0);
    return m;
  }
};
struct Form {
  Axis x, y;
  int i = 0, j = 0, z[4] = {}, k = 0;
  void term(int var, I a, I b, int idx) {
    x.g[var] += a;
    y.g[var] += b;
    x.d[var] += b * idx;
    y.d[var] -= a * idx;
    z[var] += idx * idx;
  }
  Form(Trig &t, Observation p) {
    Word h = p.code;
    int m = 0;
    for (Word a = h; a; a /= 16)
      m++;
    require(m <= Dmax && unsigned(p.k) < 3);
    for (int l = m - 1; l >= 0; l--) {
      int e = int((h >> (4 * l)) % 16) - 1;
      require(unsigned(e) < 15);
      int n = e % 3;
      if (e >= 12) {
        auto [a, b] = t.get(i, (j + 2 * n) % 6);
        term(E, -a, b, i);
        j = 3 - j;
      } else {
        int v = e < 6 ? 1 : -1, sgn = e % 6 < 3 ? 1 : -1;
        if (v > 0)
          i += sgn;
        auto [a, b] = t.get(i, (j + 2 * n) % 6);
        term(A, v * a, -v * b, i);
        term(B, v * sgn * b, v * sgn * a, i);
        if (v < 0)
          i -= sgn;
      }
    }
    j = (j + 2 * p.k) % 6;
    auto [a, b] = t.get(i, j);
    term(3, a, -b, i);
    k = m;
  }
  I err(const Box &b, I dv) const {
    I acc = z[3] * H;
    for (int l = 0; l < 3; l++)
      acc += z[l] * b.bound(l);
    return (k + 1) * 384 * H +
           I((Z(acc) * U * dv * dv + 2 * Z(H) * H - 1) / (2 * Z(H) * H));
  }
};

struct Seed {
  I angle, phase;
};
struct Cert {
  vector<Form> inner, outer;
  Seed seed;
  I v;
  int degree = 0;
  int pivot = 0;
  I lift = 0;
  static I cap6(I q) {
    q = modulo(q);
    return q * (6 * H - q);
  }
  static pair<I, I> phaseRange(I p, I w) {
    I d = abs(modulo(p) - 3 * H), l = max<I>(0, d - w), h = min(3 * H, d + w);
    return {9 * H * H - h * h, 9 * H * H - l * l};
  }
  static I phaseValue(I l, I cap) {
    return I((Z(l) * U * cap) / (9 * Z(H) * H));
  }
  Cert(const Verify &rules, const Tree &t, Seed r, const Box &b, int tilt = 0)
      : seed(r), v(b.m[V]), pivot(tilt) {
    require(rules.excluded(t));
    seed.angle = modulo(seed.angle);
    seed.phase = modulo(seed.phase);
    Trig trig(r.angle, v);
    for (auto o : t) {
      auto &g = o.val ? inner : outer;
      g.emplace_back(trig, o);
      degree = max(degree, g.back().k);
    }
    require(!inner.empty() && !outer.empty() && abs(pivot) <= Dmax);
  }
  I phase(const Box &b, const Form &a) const {
    return seed.phase + (pivot + a.i) * b.m[F] + a.j * H;
  }
  I edge(const Box &b, const Form &a, I dv, bool upper) const {
    I radius;
    I x = a.x.eval(b, dv, radius);
    radius += a.err(b, dv);
    if (!b.high(L))
      return upper ? x + radius : x - radius;
    auto [l, h] = phaseRange(phase(b, a), abs(pivot + a.i) * b.w[F]);
    return upper ? x + radius + phaseValue(b.high(L), h) + 1
                 : x - radius + phaseValue(b.low(L), l);
  }
  // Difference of the two costs over the complete phase interval.
  I phaseDiff(const Box &b, const Form &a, const Form &o) const {
    if (!b.high(L))
      return 0;
    I p = phase(b, a), q = phase(b, o);
    int h = a.i + pivot, k = o.i + pivot;
    I gap = cap6(q) - cap6(p);
    if (h == k && modulo(p - q) == 0)
      return 0;
    if (!b.w[F])
      return phaseValue(gap < 0 ? b.high(L) : b.low(L), gap) - 1;
    I fl = phaseRange(q, abs(k) * b.w[F]).first -
           phaseRange(p, abs(h) * b.w[F]).second;
    gap = max(fl, gap - 6 * H * (abs(h) + abs(k)) * b.w[F]);
    return phaseValue(gap < 0 ? b.high(L) : b.low(L), gap) - 1;
  }
  bool together(const Box &b, const Form &a, const Form &o, I dv) const {
    Axis g;
    for (int j = 0; j < 4; j++) {
      g.g[j] = o.x.g[j] - a.x.g[j];
      g.d[j] = o.x.d[j] - a.x.d[j];
    }
    I r = 0;
    I mid = g.eval(b, dv, r);
    return mid + phaseDiff(b, a, o) > r + a.err(b, dv) + o.err(b, dv);
  }
  bool covers(const Box &b, bool thorough = true) {
    I angle = abs(b.m[V] - v) + b.w[V];
    if (angle > H)
      return false;
    I dv = (angle * 10472 + 9999) / 10000;
    I top = LLONG_MIN;
    int n = -1;
    for (int j = 0; j < int(inner.size()); j++) {
      I x = edge(b, inner[j], dv, true);
      if (x > top) {
        top = x;
        n = j;
      }
    }
    if (n > 0)
      swap(inner[n], inner[0]);
    for (int i = 0; i < int(outer.size()); i++) {
      auto &o = outer[i];
      I z = edge(b, o, dv, false);
      if (z > top)
        continue;
      for (int j = 0; j < int(inner.size()); j++) {
        if (j && z > edge(b, inner[j], dv, true))
          continue;
        if (thorough && together(b, inner[j], o, dv))
          continue;
        if (i)
          swap(outer[0], outer[i]);
        return false;
      }
    }
    return true;
  }
};
