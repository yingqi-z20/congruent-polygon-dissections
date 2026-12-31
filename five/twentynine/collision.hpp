#pragma once
#include "project.hpp"
// A point in a prescribed piece and a second point in another piece
// force incompatible interiors at a common image. See 双内点.md.
namespace Collision {
struct Angle {
  int a, b, t;
  I c;
  Angle operator+(Angle v) const {
    return {a + v.a, b + v.b, t + v.t, c + v.c};
  }
  Angle operator*(int s) const { return {a * s, b * s, t * s, c * s}; }
};
struct Term {
  int id, sgn, imag;
  Angle u;
};
using Word = vector<Term>;
using Line = array<I, 6>; // xi,eta,c,x,y,constant
using Coeff = array<I, 4>;
constexpr I Q = 1 << 20;
struct System {
  const Region &V;
  Arc t;
  int ell, e;
  vector<Line> rows;
  vector<Cut> bad;
  Coeff xi{}, eta{};
  System(const Region &V, Arc t, int l, int e) : V(V), t(t), ell(l), e(e) {}
  Term base(int i, int s) const {
    if (i < 3)
      return {2, s, 0, {0, 0, 0, 0}};
    int d = i == 3 ? 1 : -1;
    return {3, s, d, {0, 0, 0, d * ell * D2}};
  }
  Word moveTo(Word z, int i, int j) const {
    const Angle u[5] = {{1, 0, 0, 0},
                        {0, -1, 0, 0},
                        {0, 0, 0, 0},
                        {0, 0, -1, ell * D2},
                        {0, 0, 1, -ell * D2}};
    const int sign[5] = {1, 1, -1, 1, -1};
    int d = sign[i] * sign[j];
    z.push_back(base(i, -1));
    for (auto &b : z) {
      b.u = u[j] + (u[i] * (-d)) + (b.u * d);
      b.imag *= d;
    }
    z.push_back(base(j, 1));
    return z;
  }
  Line plane(const Word &z, int n, int s) const {
    // s*(pi_n(z)-H)>0. Bound from below for xi,c,x >= 0, |eta|<=1/16, |y|<=x.
    Line h{};
    h[5] = -s * H() - 2;
    I angle = n * F + (1 - e) * D2;
    for (auto v : z) {
      int d = s * v.sgn;
      Angle u = v.u;
      Arc q = V.bounds(u.a, u.b) +
              Arc{min(u.t * t.l, u.t * t.r), max(u.t * t.l, u.t * t.r)} +
              (u.c - angle + (d < 0 ? N / 2 : 0));
      h[v.id] += Circle::low(q);
      if (v.imag) {
        // Re(exp(i q)(x+i r y)) = x cos q - r y sin q.
        Arc w = q + (v.imag * N / 4);
        I l = Circle::low(w), r = -Circle::low(w + N / 2);
        I m = (l + r) / 2, diff = max(m - l, r - m);
        ck(l <= r);
        h[v.id + 1] += m;
        if (v.id == 0)
          h[5] -= (diff + 15) / 16;
        else
          h[3] -= diff;
      }
    }
    return h;
  }
  void build(int a = 15, int b = 1, int c = 28) {
    Word z{{0, 1, 1, {0, 0, 0, 11 * F}}};
    Word v = moveTo(moveTo(z, 3, 0), 4, 1);
    rows.clear();
    bad.clear();
    rows.push_back(plane(moveTo(z, 0, 3), a, 1));
    rows.push_back(plane(moveTo(z, 2, 1), b, 1));
    rows.push_back(plane(v, c, -1));
    rows.push_back(plane(moveTo(z, 1, 3), 4, 1));
    rows.push_back(plane(moveTo(z, 4, 1), 25, 1));
    rows.push_back(plane(moveTo(v, 0, 3), 3, 1));
    rows.push_back(plane(moveTo(v, 2, 3), 6, 1));
    rows.push_back(plane(moveTo(v, 3, 1), 6, 1));
    rows.push_back(plane(moveTo(v, 4, 0), 26, 1));
    for (int j = 0; j < 29; j++) {
      rows.push_back(plane(z, j, -1));
      if (j != c)
        rows.push_back(plane(v, j, -1));
    }
    rows.push_back({U, 0, 0, 0, 0, 0});
    rows.push_back({0, U, 0, 0, 0, U / 16});
    rows.push_back({0, -U, 0, 0, 0, U / 16});
  }
  bool solve() {
    Line x{}, y{};
    for (int k = 0; k < 6; k++) {
      x[k] = rows[0][k] - rows[2][k];
      y[k] = rows[1][k] - rows[2][k];
    }
    Z d = Z(x[0]) * y[1] - Z(x[1]) * y[0];
    if (!d)
      return false;
    for (int i = 0; i < 4; i++) {
      Z a = Q * (Z(x[1]) * y[i + 2] - Z(x[i + 2]) * y[1]) / d;
      Z b = Q * (Z(x[i + 2]) * y[0] - Z(x[0]) * y[i + 2]) / d;
      if (mag(a) > 64 * Q || mag(b) > 64 * Q)
        return false;
      xi[i] = I(a);
      eta[i] = I(b);
    }
    return true;
  }
  bool certify() {
    if (!solve())
      return false;
    for (auto &row : rows) {
      Coeff w{};
      I den = Q;
      for (int i = 0; i < 4; i++) {
        Z z = Z(row[i + 2]) * Q + Z(row[0]) * xi[i] + Z(row[1]) * eta[i];
        if (mag(z) > Z(1) << 60)
          return false;
        w[i] = I(z);
        while (abs(w[i]) / den > 3 * U)
          den *= 2;
      }
      // Failure allows w[0]c+w[1]x+w[2]y+w[3] <= 0.
      Cut f{w[0] / den, w[1] / den, w[2] / den, -w[3] / den + 9};
      f.bound();
      bad.push_back(f);
    }
    return true;
  }
};
} // namespace Collision
