#pragma once
#include "check.hpp"
struct Disc : Rules {
  C w[3], v[2], t[2], r[6], u[15], step[15];
  double e, c, eps;
  Disc(int b) : Rules(b) {}
  void setup(const Box &b, double gap) {
    for (int k = 0; k < 3; k++)
      w[k] = rot(120 * k);
    v[0] = rot(60 * b.at(V));
    v[1] = conj(v[0]);
    t[0] = C(b.at(A), b.at(B));
    t[1] = conj(t[0]);
    c = b.at(L);
    e = b.at(E);
    eps = gap;
    for (int k = 0; k < 3; k++) {
      for (int d = 0; d < 2; d++) {
        int x = 3 * d + k;
        u[x] = v[d];
        step[x] = conj(w[k]) * t[d];
        u[x + 6] = v[1 - d];
        step[x + 6] = -u[x + 6] * step[x];
      }
      u[k + 12] = -1.;
      step[k + 12] = conj(w[k]) * e;
    }
  }
  struct Pt {
    C b, z;
  };
  struct Data {
    Mask m = all;
    int p[3];
  };
  void sense(Pt a, Data &d) const {
    for (int k = 0; k < 3; k++) {
      C h = conj(w[k]) + a.z;
      double x = dot(a.b, h) + .5 * c * norm(h);
      d.p[k] = x > eps ? 0 : x < -eps ? 1 : 2;
    }
  }
  Pt neighbor(Pt a, int x) const { return {u[x] * a.b, u[x] * a.z + step[x]}; }
  int infer(Data &a, int e) const {
    Mask m;
    return update(a.m, a.p, m) ? e < 0 ? 1 : m[e] : 0;
  }
  int test(Pt a, int back, int d, Data &q) const {
    sense(a, q);
    if (d > 0)
      for (int j = 14; j >= 0; j--)
        if (j != back) {
          Data f;
          int mask = test(neighbor(a, j), rev(j), d - 1, f);
          if (!mask)
            return 0;
          q.m[j] = mask;
        }
    return infer(q, back);
  }
  bool extract(Pt a, int back, int d, int need, Word code, Tree &tree) const {
    Data q;
    sense(a, q);
    if (d > 0)
      for (int j = 14; j >= 0; j--)
        if (j != back) {
          Data f;
          int m = q.m[j] = test(neighbor(a, j), rev(j), d - 1, f);
          if (!m)
            return extract(neighbor(a, j), rev(j), d - 1, 0, code * 16 + j + 1,
                           tree);
        }
    auto ok = [&]() { return !(infer(q, back) & ~need); };
    if (!ok())
      return false;
    for (int j = 14; j >= 0; j--)
      if (q.m[j] != all[j]) {
        int v = q.m[j];
        q.m[j] = all[j];
        if (!ok())
          q.m[j] = v;
      }
    for (int k = 0; k < 3; k++)
      if (q.p[k] != 2) {
        int old = q.p[k];
        q.p[k] = 2;
        if (!ok()) {
          tree.push_back({code, k, old});
          q.p[k] = old;
        }
      }
    for (int j = 0; j < 15; j++)
      if (q.m[j] != all[j]) {
        if (!extract(neighbor(a, j), rev(j), d - 1, q.m[j], code * 16 + j + 1,
                     tree))
          return false;
      }
    return true;
  }
  bool find(I theta, double x, int d, Tree &t, I &y) const {
    Pt a{rot(60 * double(theta) / H), 0.};
    a.z = -x * a.b - 1.;
    Data q;
    if (test(a, -1, d, q))
      return false;
    y = llround(a.b.imag() * H);
    t.clear();
    return extract(a, -1, d, 0, 0, t);
  }
};
