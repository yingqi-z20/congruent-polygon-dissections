#pragma once
#include "../../../seventeen/logic.hpp"
#include <iostream>
// Rebuild the clauses from the lattice. When Logic finds no assignment,
// a second solver must independently establish the same impossibility.
struct DualCheck : Logic {
  using Row = array<int, 3>;
  struct Cell {
    Row left, right;
  };
  vector<Cell> cs;
  vector<vector<int>> occ;
  vector<int> trail, val, agenda;
  explicit DualCheck(int r, Fold f = {0, 0, 0})
      : Logic(r, f), occ(cn), val(cn) {
    for (int t = 0; t < mid / 2; t++) {
      auto [i, j] = xy[t];
      int l = 2 * loc(i - 1, j), b = 2 * loc(i, j - 1), p = 2 * loc(i, j);
      int g = 2 * loc(i + 1, j) + 1, h = 2 * loc(i, j + 1) + 1;
      cs.push_back({{l, b, p + 1}, {g, h, p}});
      for (int u : {l, b, p + 1, g, h, p})
        occ[u].push_back(t);
    }
  }
  bool set(int u, int vv) {
    if (val[u])
      return val[u] == vv;
    val[u] = vv;
    trail.push_back(u);
    for (int t : occ[u])
      agenda.push_back(t);
    return true;
  }
  static int stat(const Row &r, const vector<int> &v) {
    int s = 0;
    for (int k : r)
      s += v[k] == 1 ? 4 : !v[k];
    return s;
  }
  bool reduce(const Row &row, int a, int b, bool req) {
    if (a >= 8)
      return false;
    if (!b || a >= 4)
      for (int u : row)
        if (val[u] != 1 && !set(u, -1))
          return false;
    if (b >= 4 || req) {
      if (a == 0)
        return false;
      if (a == 1)
        for (int u : row)
          if (!val[u])
            return set(u, 1);
    }
    return a < 4 || b > 0;
  }
  bool sat() {
    while (agenda.size()) {
      int t = agenda.back();
      agenda.pop_back();
      auto [l, r] = cs[t];
      int a = stat(l, val), b = stat(r, val);
      if (!reduce(r, b, a, !t) || !reduce(l, a, b, !t))
        return false;
    }
    const Row *next = nullptr;
    int best = 4;
    for (int i = 0; i < int(cs.size()); i++) {
      auto &l = cs[i].left;
      auto &r = cs[i].right;
      int a = stat(l, val), b = stat(r, val);
      if ((!i || a >= 4) && b < best) {
        next = &r;
        best = b;
      }
      if ((!i || b >= 4) && a < best) {
        next = &l;
        best = a;
      }
    }
    if (!next)
      return true;
    auto p = trail.size();
    for (int u : *next)
      if (!val[u]) {
        if (set(u, 1) && sat())
          return true;
        agenda.clear();
        while (trail.size() > p) {
          val[trail.back()] = 0;
          trail.pop_back();
        }
      }
    return false;
  }
  template <class F> bool run(F f, int root = -1) {
    bool b = Logic::run(f, root);
    if (!b) {
      trail.clear();
      agenda.clear();
      for (int i = 0; i < cn; i++)
        val[i] = !f(i) ? -1 : (i == root);
      if (root >= 0 && val[root] < 0)
        return false;
      for (int i = 0; i < int(cs.size()); i++)
        agenda.push_back(i);
      ck(!sat());
    }
    return b;
  }
};
#if defined(AUDIT)
using Engine = DualCheck;
#else
using Engine = Logic;
#endif
