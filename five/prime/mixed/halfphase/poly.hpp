#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using L = long long;
struct W {
  L x = 0, y = 0, z = 0, w = 0;
  L at(W p) const { return x * p.x + y * p.y + z * p.z + w * p.w; }
  L val(W p) const { return x * p.x + y * p.y + z * p.z; }
  W operator-() const { return {-x, -y, -z, -w}; }
  W reduce() {
    L d = gcd(gcd(x, y), gcd(z, w));
    if (!d)
      return *this;
    if (w < 0)
      d = -d;
    return {x / d, y / d, z / d, w / d};
  }
  W cross(W b) const {
    return {y * b.z - z * b.y, z * b.x - x * b.z, x * b.y - y * b.x, 0};
  }
  bool operator==(W b) const {
    return x == b.x && y == b.y && z == b.z && w == b.w;
  }
  W mul(L k) const { return {k * x, k * y, k * z, k * w}; }
  W operator+(W b) const { return {x + b.x, y + b.y, z + b.z, w + b.w}; }
  friend ostream &operator<<(ostream &o, W v) {
    return o << v.x << " " << v.y << " " << v.z << " " << v.w;
  }
};
struct Region {
  vector<W> p, f;
  vector<uint64_t> have;
  Region() = default;
  void init() {
    // A, B, T
    f = {{1, 0, 0, 0},
         {-1, 1, 0, 0},
         {-1, -1, 0, 2},
         {0, 0, 1, 0},
         {0, 0, -1, 2}};
    for (auto x : {W{}, W{0, 2}, W{1, 1}})
      for (int i : {0, 2})
        p.push_back({x.x, x.y, i, 1});
    refresh();
  }
  void refresh() {
    have.assign(p.size(), 0);
    assert(f.size() < 64);
    for (int i = 0; i < int(p.size()); ++i)
      for (int j = 0; j < int(f.size()); ++j) {
        auto v = f[j].at(p[i]);
        assert(v >= 0);
        if (!v)
          have[i] |= 1ull << j;
      }
  }
  void compress() {
    uint64_t all = 0;
    for (auto m : have)
      all |= m;
    if (f.size() > 24) {
      // In dimension 3 every facet has at least three vertices.
      // On a split plane (dimension 2) keep that plane and every edge.
      uint64_t common = all;
      for (auto m : have)
        common &= m;
      for (int j = 0; j < int(f.size()); ++j) {
        int n = 0;
        for (auto m : have)
          n += (m >> j) & 1;
        if (n < (common ? 2 : 3))
          all &= ~(1ull << j);
      }
    }
    if (all + 1 == (1ull << f.size()))
      return;
    vector<W> h;
    for (int j = 0; j < int(f.size()); ++j)
      if (all >> j & 1)
        h.push_back(f[j]);
    f = std::move(h);
    refresh();
  }
  Region cut(W a, bool equal = false) const {
    Region t;
    t.f = f;
    t.f.push_back(a);
    assert(p.size() < 100);
    L s[100];
    for (int i = 0; i < int(p.size()); ++i) {
      s[i] = a.at(p[i]);
      if (s[i] == 0 || (!equal && s[i] > 0))
        t.p.push_back(p[i]);
    }
    for (int i = 0; i < int(p.size()); ++i)
      if (s[i] > 0)
        for (int j = 0; j < int(p.size()); ++j)
          if (s[j] < 0) {
            uint64_t k = have[i] & have[j];
            if (!(k & (k - 1)))
              continue;
            W b = f[__builtin_ctzll(k)];
            bool good = false;
            k &= k - 1;
            while (k) {
              if (!(b.cross(f[__builtin_ctzll(k)]) == W{})) {
                good = true;
                break;
              }
              k &= k - 1;
            }
            if (good) {
              auto x = (p[j].mul(s[i]) + p[i].mul(-s[j])).reduce();
              t.p.push_back(x);
            }
          }
    assert(!t.p.empty());
    t.refresh();
    t.compress();
    return t;
  }
  // min,max floor on relative interior. state: 0 both impossible; 1 plus; 2
  // minus; 3 both; 4 ambiguous
  int state(W a, W &split) const {
    L l = 0, b = 1, r = 0, d = 1;
    for (int i = 0; i < int(p.size()); ++i) {
      L x = a.at(p[i]), y = p[i].w;
      if (!i || x * b < l * y)
        l = x, b = y;
      if (!i || x * d > r * y)
        r = x, d = y;
    }
    if (l * d == r * b && l % b == 0)
      return (l / b) % 2 ? 0 : 3;
    L j = (l - (l % b + b) % b) / b + 1;
    if (r <= d * j)
      return (j % 2) ? 1 : 2;
    L k = (r - (r % d + d) % d) / d - (r % d == 0);
    split = a;
    split.w -= (k + j) / 2;
    return 4;
  }
  void dump(ostream &o) const {
    o << p.size();
    for (auto x : p)
      o << " " << x;
    o << "\n";
  }
};
