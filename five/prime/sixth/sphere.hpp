#pragma once
#include "check.hpp"
struct Sphere {
  static I down(I z) { return z >= 0 ? z / U : -((-z + U - 1) / U); }
  static I up(I z) { return -down(-z); }
  struct Arc {
    I ax, bx, y, c;
    bool inner;
    bool works(I x) const {
      I l = x + ax, h = x + bx;
      auto value = [&](I t) {
        return 2 * Z(H) * H * t + Z(c) * (Z(t) * t + Z(y) * y);
      };
      if (inner)
        return value(l) < 0 && value(h) < 0;
      if (Z(c) * y > H * H)
        return true;
      if (Z(c) * l >= -H * H)
        return value(l) > 0;
      if (Z(c) * h <= -H * H)
        return value(h) > 0;
      return false;
    }
    // Candidate segment around the outside end of this radius.
    bool trim(double &lo, double &hi) const {
      double p = double(c) * y / (H * H);
      if (p > 1.)
        return !inner;
      double t = sqrt(max(0., 1. - p * p)), h = -double(y) * p / (1. + t);
      if (inner) {
        hi = min(hi, h - bx);
        if (c)
          lo = max(lo, -double(H) * H * (1. + t) / c - ax);
      } else if (c && -double(H) * H * (1. + t) / c - bx > hi) {
      } else
        lo = max(lo, h - ax);
      return lo < hi;
    }
  };
  vector<Arc> arcs;
  bool covers(Cert &a, const Box &b) {
    I angle = abs(b.m[V] - a.v) + b.w[V];
    if (angle > H)
      return false;
    I dv = (angle * 10472 + 9999) / 10000;
    require(abs(a.lift) <= 4 * H);
    arcs.clear();
    double lo = -12. * H, hi = 12. * H;
    for (bool inner : {true, false})
      for (const Form &f : inner ? a.inner : a.outer) {
        I xw, yw;
        I mx = f.x.eval(b, dv, xw), my = f.y.eval(b, dv, yw) + a.lift * U;
        I err = f.err(b, dv);
        xw += err;
        yw += err;
        Arc arc{down(mx - xw), up(mx + xw),
                inner ? up(abs(my) + yw) : max<I>(0, down(abs(my) - yw)),
                inner ? b.high(L) : b.low(L), inner};
        if (!arc.trim(lo, hi))
          return false;
        arcs.push_back(arc);
      }
    if (!(lo < hi && lo >= -12. * H && hi <= 12. * H))
      return false;
    I x = llround((lo + hi) * .5);
    if (abs(x) > 12 * H)
      return false;
    for (auto &arc : arcs)
      if (!arc.works(x))
        return false;
    return true;
  }
};
