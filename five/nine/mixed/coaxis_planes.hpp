#pragma once
#include "coaxis_states.hpp"
struct GlobalAngles {
  struct U {
    I x = 0, y = 0;
  };
  static constexpr int A = 9;
  TreeSolver::Box b{};
  U table[A * 2 + 1][9][4] = {};
  int calls = 0;
  void setup(TreeSolver::Box z) {
    if (b.a == z.a && b.b == z.b && b.da == z.da && b.db == z.db)
      return;
    b = z;
    for (auto &ar : table)
      for (auto &a : ar)
        a[0] = {0, 0};
  }
  const U *get(int n, int j) {
    if (abs(n) > A)
      throw std::logic_error("word");
    auto *q = table[n + A][(j % 9 + 9) % 9];
    if (!q->x && !q->y) {
      calls++;
      for (int k = 0; k < 4; k++) {
        I v = n * (b.b + (k & 2 ? b.db : -b.db)) -
              (b.a + (k & 1 ? b.da : -b.da)) + H * ((j % 9 + 9) % 9) + H / 2;
        D e = unit(v);
        q[k] = {e.x, e.y};
      }
    }
    return q;
  }
};
struct Bundle {
  using Tree = TreeSolver::Tree;
  using Box = TreeSolver::Box;
  struct Piece {
    int sig, n, j, kind;
  }; // n beta + j*40+20-theta ; kind c, t, bar t, p, bar p
  using Form = vector<Piece>;
  using Word = vector<int>;
  struct Plane {
    Form form;
    int top;
  };
  vector<Plane> paths;
  D seed;
  int inv;
  void add(const Word &path, int wall, bool out) {
    int j = -1 - wall, n = 0, rev = 1, s = out ? -1 : 1;
    Plane v;
    v.top = s;
    for (auto k = path.rbegin(); k != path.rend(); k++) {
      int op = *k;
      if (op == OS)
        rev = -rev;
      else if (op == OW1)
        j += rev * 3;
      else if (op == OW2)
        j -= rev * 3;
      else if (op == OH) {
        v.form.push_back({s, n, j, 0});
        s = -s;
      } else if (op == OT) {
        v.form.push_back({s, n, j, rev});
        n += rev;
        if (inv)
          rev = -rev;
      } else if (op == OIv) {
        if (inv)
          rev = -rev;
        n -= rev;
        v.form.push_back({-s, n, j, rev});
      } else
        check(false);
    }
    v.form.push_back({s, n, j, rev * 2});
    check(v.form.size() <= 10);
    paths.push_back(std::move(v));
  }
  void observed(TreeSolver &s, V z, int yes, Word &w) {
    if (yes == 3)
      return;
    if (yes == 2) {
      for (int i = 0; i < 9; i++)
        add(w, i, false);
    } else {
      int wall = 0;
      double val = -20;
      for (int i = 0; i < 9; i++) {
        V m = polar(1., -(s.a.a + 20 + 40 * i) * acos(-1.) / 180);
        if (real(z * m) > val) {
          val = real(z * m);
          wall = i;
        }
      }
      add(w, wall, true);
    }
  }
  int convert(TreeSolver &s, V z, Word &w, const Tree &t, int &idx) {
    check(idx >= 0 && w.size() <= 27);
    auto q = t[idx--];
    check(1 <= q.g && q.g <= 3 && 1 <= q.k && q.k <= 3 && 0 <= q.b &&
          q.b < 32768);
    States::Site dom = {{States::all, States::all, States::all}};
    observed(s, z, q.g, w);
    w.push_back(OS);
    observed(s, conj(z), q.k, w);
    w.pop_back();
    for (int j = q.b; j; j &= j - 1) {
      int k = __builtin_ctz(j), l = k % 5;
      int n = w.size();
      if (k >= 5)
        w.push_back(k < 10 ? OW1 : OW2);
      if (l && !(l & 1))
        w.push_back(OS);
      w.push_back(l == 0 ? OH : l <= 2 ? OT : OIv);
      int allowed = convert(s, s.move(z * s.rot[k / 5], l), w, t, idx);
      dom.m[k / 5] &= s.moves[l][allowed];
      w.resize(n);
    }
    return s.reduce(q.g, q.k, dom).m[0];
  }
  void init(TreeSolver &s, TreeSolver::Cert &t) {
    inv = s.a.alpha;
    seed = t.root;
    paths.clear();
    Word ww;
    int idx = t.tree.size() - 1;
    V v = V(double(seed.x) / H, double(seed.y) / H);
    check(convert(s, v, ww, t.tree, idx) == 0 && idx == -1);
  }
  struct Half {
    I a, b, c, x, y, top;
    I at(I c0, I x0, I y0) const { return top * H - c * c0 - x * x0 - y * y0; }
    I gain(I dc, I dx, I dy) const {
      return abs(c) * dc + abs(x) * dx + abs(y) * dy;
    }
  };
  vector<Half> eq;
  Box slab = {};
  bool ready = false;

  void build(GlobalAngles &s) {
    auto v = s.b;
    if (ready && slab.a == v.a && slab.b == v.b && slab.da == v.da &&
        slab.db == v.db)
      return;
    check(v.da <= H / 4 && v.db <= H / 16);
    slab = v;
    ready = true;
    eq.clear();
    eq.reserve(paths.size() * 4);
    I h = cosine(H / 2);
    for (auto &p : paths) {
      Half u[4];
      I err = 2;
      for (auto &z : u)
        z = {0, 0, 0, 0, 0, p.top * h};
      for (auto &t : p.form) {
        auto *q = s.get(t.n, t.j);
        I e = 2 + (sq(v.da) + sq(t.n * v.db) + 4 * H - 1) / (4 * H);
        err += (t.kind ? 4 : 1) * e;
        for (int k = 0; k < 4; k++) {
          auto &r = u[k];
          I x = t.sig * q[k].x, y = (t.kind > 0 ? -1 : 1) * t.sig * q[k].y;
          if (!t.kind)
            r.c += x;
          else if (abs(t.kind) == 1) {
            r.x += x;
            r.y += y;
          } else {
            r.a = x;
            r.b = y;
          }
        }
      }
      for (int j = 0; j < 4; j++) {
        u[j].top -= err;
        if ((j & 2) && u[j].x == u[j - 2].x && u[j].y == u[j - 2].y &&
            u[j].c == u[j - 2].c && u[j].a == u[j - 2].a &&
            u[j].b == u[j - 2].b)
          continue;
        eq.push_back(u[j]);
      }
    }
  }

  struct Point {
    I x, y;
  };
  static constexpr int dmax = 2 * H;
  bool lp(Point &p, const Box &t, bool entire) {
    int n = (int)eq.size();
    check(abs(p.x) <= dmax && abs(p.y) <= dmax);
    check(abs(t.c) + t.dc <= H && abs(t.x) + t.dx <= 2 * H &&
          abs(t.y) + t.dy <= 2 * H);
    I x = p.x, y = p.y;
    auto bound = [&](const Half &e) {
      return e.at(t.c, t.x, t.y) - (entire ? e.gain(t.dc, t.dx, t.dy) : 0);
    };
    // Solve incrementally: cut the new line against earlier constraints
    for (int i = 0; i < n; i++) {
      const Half &z = eq[i];
      I r = bound(z);
      if (z.a * x + z.b * y < r)
        continue;
      double a = z.a, b = z.b;
      double h = (r - 4 * double(H)) / (a * a + b * b);
      double s = a * h, u = b * h;
      double lo = -8, hi = 8;
      auto clip = [&](double A, double B, double C) -> bool {
        double num = C - A * s - B * u;
        double den = A * b - B * a;
        if (den > 0)
          hi = min(hi, num / den);
        else if (den < 0)
          lo = max(lo, num / den);
        else
          return num >= 0;
        return lo <= hi;
      };
      if (!clip(1, 0, dmax - 4) || !clip(-1, 0, dmax - 4) ||
          !clip(0, 1, dmax - 4) || !clip(0, -1, dmax - 4))
        return false;
      for (int j = 0; j < i; j++) {
        auto &e = eq[j];
        if (!clip(e.a, e.b, bound(e) - 4 * double(H)))
          return false;
      }
      double l = clamp((b * x - a * y) / (a * a + b * b), lo, hi);
      if (!(abs(s + b * l) <= dmax + 1 && abs(u - a * l) <= dmax + 1))
        return false;
      x = I(round(s + b * l));
      y = I(round(u - a * l));
      if (abs(x) > dmax || abs(y) > dmax)
        return false;
    }
    if (abs(x) > dmax || abs(y) > dmax)
      return false;
    for (auto &e : eq)
      if (e.a * x + e.b * y >= bound(e))
        return false;
    p = {x, y};
    return true;
  }
  bool test(GlobalAngles &g, const Box &t, int mode = 1) {
    build(g);
    Point p = {seed.x, seed.y};
    if (lp(p, t, true)) {
      seed = {p.x, p.y, 0};
      return true;
    }
    if (!mode)
      return false;
    if (!lp(p, t, false))
      return false;
    seed = {p.x, p.y, 0};
    for (int j = 0; j < 8; j++) {
      Box b = t;
      int k = j ^ (j >> 1);
      b.c += (k & 1 ? 1 : -1) * t.dc;
      b.x += (k & 2 ? 1 : -1) * t.dx;
      b.y += (k & 4 ? 1 : -1) * t.dy;
      b.dc = b.dx = b.dy = 0;
      if (!lp(p, b, false))
        return false;
    }
    return true;
  }
};
