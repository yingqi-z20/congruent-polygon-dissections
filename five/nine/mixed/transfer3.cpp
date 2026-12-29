// Exhaustive signed six-orbit cancellations for type III. See 六阶三保向.md.
// The five centres are (2L-H-rV)/sqrt(-3) in that order. A component
// has at most one still free root, since one match fixes the next centre.
#ifdef NDEBUG
#error "Assertions are required"
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <set>
#include <vector>
using namespace std;
struct E {
  int a = 0, b = 0;
  E operator+(E u) const { return {a + u.a, b + u.b}; }
  E operator-() const { return {-a, -b}; }
  E operator-(E u) const { return *this + (-u); }
  E operator*(E u) const {
    return {a * u.a - b * u.b, a * u.b + b * u.a + b * u.b};
  }
  E bar() const { return {a + b, -b}; }
  int norm() const { return a * a + b * b + a * b; }
  bool zero() const { return !a && !b; }
  bool operator==(E u) const { return a == u.a && b == u.b; }
  E div(E u) const {
    E n = (*this) * u.bar();
    int d = u.norm();
    assert(d && (n.a % d) == 0 && (n.b % d) == 0);
    return {n.a / d, n.b / d};
  }
};
constexpr E R[6] = {{1}, {0, 1}, {-1, 1}, {-1}, {0, -1}, {1, -1}};
// a*root + (h*H+v*V)/6
struct F {
  E a, h, v;
  F operator+(F u) const { return {a + u.a, h + u.h, v + u.v}; }
  F operator-(F u) const { return {a - u.a, h - u.h, v - u.v}; }
  F operator*(E z) const { return {a * z, h * z, v * z}; }
  bool zero() const { return a.zero() && h.zero() && v.zero(); }
};
struct State {
  F c[5] = {};
  int known = 0, rm = 0, root = 0, id[5] = {};
  E hh, vv; // hh*H + vv*V = 0
};
F slot[20];
int group[20];
int sg[5] = {1, 1, -1, -1, -1};
int rv[5] = {0, 0, 0, 1, 5};

long long nodes[20] = {}, leaves = 0, ratios = 0;
set<vector<int>> saved;
void build() {
  int a = 0, b = 10;
  for (int g = 0; g < 5; g++)
    for (int i : {1, -1})
      for (int j : {1, -1}) {
        int p = i * j * sg[g] > 0 ? a++ : b++;
        slot[p] = {{}, {6 * i}, R[rv[g]] * E{6 * j}};
        group[p] = g;
      }
}
bool testeq(E h, E v, const State &t) {
  if (t.vv.zero())
    return h.zero() && v.zero();
  return h * t.vv == v * t.hh;
}
bool accepteq(F eq, State &t) {
  // Either the equality specifies the root, or it restricts H,V.
  if (!eq.a.zero()) {
    E x = (-eq.h).div(eq.a), y = (-eq.v).div(eq.a);
    for (int k = 0; k < 5; k++)
      if (t.id[k] == t.root) {
        F &z = t.c[k];
        z.h = z.h + x * z.a;
        z.v = z.v + y * z.a;
        z.a = {};
        t.id[k] = -1;
      }
    return true;
  }
  if (!t.vv.zero())
    return testeq(eq.h, eq.v, t);
  if (eq.v.zero())
    return eq.h.zero();
  if (eq.h.norm() != eq.v.norm())
    return false;
  for (E r : R)
    if (eq.h == r * eq.v)
      return false;
  t.hh = eq.h;
  t.vv = eq.v;
  ratios++;
  return true;
}
void report(const State &t) {
  leaves++;
  vector<int> s;
  auto put = [&](E e) {
    s.push_back(e.a);
    s.push_back(e.b);
  };
  for (int k = 0; k < 5; k++) {
    s.push_back(t.id[k]);
    put(t.c[k].a);
    put(t.c[k].h);
    put(t.c[k].v);
  }
  put(t.hh);
  put(t.vv);
  for (int v : s)
    assert(v >= -1000 && v <= 1000);
  if (saved.insert(s).second) {
    for (int v : s)
      printf("%d ", v);
    puts("");
  }
}
void go(State t, int d) {
  assert(d <= 10);
  nodes[d]++;
  // Only one component may have active slots. Already completed
  // components retain their generators for reconstructing the answers.
  for (int i = 0; i < 20; i++)
    if (!(t.rm >> i & 1) && (t.known >> group[i] & 1)) {
      auto id = t.id[group[i]];
      assert(id == -1 || id == t.root);
    }
  if (t.rm == (1 << 20) - 1) {
    report(t);
    return;
  }
  int i = -1;
  for (int j = 0; j < 20; j++)
    if (!(t.rm >> j & 1) && (t.known >> group[j] & 1)) {
      i = j;
      break;
    }
  if (i < 0) {
    int g = 0;
    while (t.known >> g & 1)
      g++;
    t.known |= 1 << g;
    t.root = g + 1;
    t.id[g] = t.root;
    t.c[g] = {{1}, {}, {}};
    go(t, d);
    return;
  }
  // Cancel any pair already equal up to a sixth root before branching.
  F x = t.c[group[i]] + slot[i];
  int start = i < 10 ? 10 : 0;
  for (int j = start; j < start + 10; j++)
    if (!(t.rm >> j & 1) && (t.known >> group[j] & 1)) {
      F y = t.c[group[j]] + slot[j];
      for (E r : R) {
        F eq = x - y * r;
        if (eq.a.zero() && testeq(eq.h, eq.v, t)) {
          t.rm |= (1 << i) | (1 << j);
          go(t, d + 1);
          return;
        }
      }
    }
  for (int j = start; j < start + 10; j++)
    if (!(t.rm >> j & 1)) {
      int g = group[j];
      for (E r : R) {
        State u = t;
        if (!(t.known >> g & 1)) {
          u.known |= 1 << g;
          u.c[g] = x * r - slot[j];
          u.id[g] = x.a.zero() ? -1 : t.root;
        } else if (!accepteq(x * r - (t.c[g] + slot[j]), u))
          continue;
        u.rm |= (1 << i) | (1 << j);
        go(u, d + 1);
      }
    }
}
int main() {
  build();
  go({}, 0);
  assert(saved.size() == 589686);
  for (int k = 0; k <= 10; k++)
    fprintf(stderr, "%d %lld ", k, nodes[k]);
  fprintf(stderr, "leaves %lld ratios %lld saved %zu\n", leaves, ratios,
          saved.size());
}
