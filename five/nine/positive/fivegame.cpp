// On a full five-colour assignment find a linear functional proving that
// every finite change propagates. Integers throughout. Input via fivecol.py.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <map>
#include <random>
#include <set>
#include <vector>
#ifdef NDEBUG
#error "Assertions must be enabled"
#endif
using namespace std;
using V = array<int, 6>;
using M = array<int, 5>;
V neg(V a) {
  for (int &h : a)
    h = -h;
  return a;
}
V minusv(V a, V b) {
  for (int k = 0; k < 6; k++)
    a[k] -= b[k];
  return a;
}
int dot(V a, V b) {
  int c = 0;
  for (int k = 0; k < 6; k++)
    c += a[k] * b[k];
  return c;
}
V unit(int i) {
  V a{};
  i = (i + 9) % 9;
  if (i < 6)
    a[i] = 1;
  else
    a[i - 3] = a[i - 6] = -1;
  return a;
}
struct Lit {
  V p;
  int id;
  bool yes;
};
struct Game {
  struct Arc {
    int id;
    V v;
  };
  struct Choice {
    Arc arc[3];
    int n = 0;
  };
  array<Choice, 5> opts[105];
  int count[105] = {};
  Game(int angle, V w, M m) {
    V step[18] = {};
    int mv[18] = {};
    for (int j = 0; j < 18; j++) {
      step[j] =
          j < 9 ? unit(j) : (angle == 110 ? neg(unit(j - 1)) : unit(j + 6));
      mv[j] = (dot(w, step[j]) % 5 + 5) % 5;
    }
    auto L = [&](int h, int i, bool good = true) -> Lit {
      int u = i < 18 ? (h + mv[i]) % 5 : h;
      return {i < 18 ? step[i] : V{}, u * 21 + i,
              ((m[u] >> i & 1) != 0) == good};
    };
    auto clause = [&](initializer_list<Lit> row) {
      int cnt = 0;
      for (auto &r : row)
        cnt += r.yes;
      assert(cnt == 1);
      for (auto &r : row) {
        assert(count[r.id] < 5);
        auto &o = opts[r.id][count[r.id]++];
        for (auto &s : row)
          if (r.yes != s.yes)
            o.arc[o.n++] = {s.id, minusv(s.p, r.p)};
      }
    };
    for (int h = 0; h < 5; h++)
      for (int i = 0; i < 3; i++) {
        for (int j = i; j < 9; j += 3) {
          auto a = Lit{V{}, h * 21 + j, bool(m[h] >> j & 1)};
          auto b = Lit{V{}, h * 21 + j + 9, bool(m[h] >> (j + 9) & 1)};
          clause({L(h, i + 18, false), a, b});
        }
        for (int j : {(i + 2) % 3, 9 + (i + 1) % 3})
          clause({L(h, 18 + i), L(h, j), L(h, j + 3), L(h, j + 6)});
      }
    for (int i = 0; i < 105; i++)
      assert(count[i] == (i % 21 < 18 ? 2 : 5));
  }
  int prove(V v) {
    int gain[105][5][3];
    for (int i = 0; i < 105; i++)
      for (int j = 0; j < count[i]; j++) {
        auto &o = opts[i][j];
        for (int k = 0; k < o.n; k++)
          gain[i][j][k] = dot(v, o.arc[k].v);
      }
    array<int, 105> prev{}, now{};
    for (int it = 1; it <= 70; it++) {
      bool ok = true;
      for (int i = 0; i < 105; i++) {
        int a = 0;
        for (int j = 0; j < count[i]; j++) {
          auto &o = opts[i][j];
          int b = 1000000000;
          for (int k = 0; k < o.n; k++)
            b = min(b, gain[i][j][k] + prev[o.arc[k].id]);
          a = max(a, b);
        }
        now[i] = a;
        if (a < 1)
          ok = false;
      }
      if (ok)
        return it;
      if (now == prev)
        break;
      prev = now;
    }
    return 0;
  }
};
// Lower bounds for the rational dimension via elimination modulo 101.
struct Rank {
  V basis[6] = {};
  int n = 0;
  void add(V x) {
    for (int j = 0; j < 6; j++)
      if (x[j] % 101) {
        if (!basis[j][j]) {
          basis[j] = x;
          n++;
          return;
        }
        int b = x[j] % 101;
        for (int i = j; i < 6; i++)
          x[i] =
              ((x[i] % 101) * (basis[j][j] % 101) - b * (basis[j][i] % 101)) %
              101;
      }
  }
};
V times_c(V x) {
  V y{};
  for (int i = 0; i < 6; i++)
    for (int j : {i - 1, i + 1}) {
      auto e = unit(j);
      for (int k = 0; k < 6; k++)
        y[k] += x[i] * e[k];
    }
  return y;
}
int verify(const Game &A, M m, M r) {
  bool seen[105] = {};
  V pos[105] = {};
  auto change = [&](int i) {
    return ((m[i / 21] ^ r[i / 21]) >> (i % 21) & 1) != 0;
  };
  Rank W, U;
  for (int start = 0; start < 105; start++)
    if (!seen[start] && change(start)) {
      seen[start] = true;
      vector<int> stack{start};
      while (!stack.empty()) {
        int i = stack.back();
        stack.pop_back();
        for (int j = 0; j < A.count[i]; j++) {
          auto &o = A.opts[i][j];
          int found = 0;
          for (int k = 0; k < o.n; k++) {
            int t = o.arc[k].id;
            if (!change(t))
              continue;
            found++;
            V q = minusv(pos[i], neg(o.arc[k].v));
            if (!seen[t]) {
              pos[t] = q;
              seen[t] = true;
              stack.push_back(t);
            } else {
              V b = minusv(q, pos[t]);
              W.add(b);
              U.add(b);
              U.add(times_c(b));
            }
          }
          assert(found == 1);
        }
      }
    }
  if (W.n < 4)
    return -1;
  if (W.n == 4 && U.n != 6)
    return -1;
  return W.n;
}
M colors(M m) {
  M z{};
  for (int i = 0; i < 5; i++)
    z[i] = __builtin_popcount(unsigned(m[i] >> 18));
  return z;
}
int main() {
  V w;
  M m;
  vector<V> dirs;
  mt19937 g(95871);
  for (int j = 0; j < 600; j++) {
    V v;
    for (int &h : v) {
      int top = j < 15 ? 1 : j < 60 ? 5 : 20;
      h = int(g() % (2 * top + 1)) - top;
    }
    dirs.push_back(v);
  }
  for (int angle : {110, 240}) {
    int n = 0;
    cin >> n;
    assert(n == (angle == 110 ? 4914 : 540));
    map<V, set<M>> groups;
    for (int i = 0; i < n; i++) {
      for (int &h : w)
        cin >> h;
      for (int &h : m)
        cin >> h;
      assert(cin);
      assert(groups[w].insert(m).second);
    }
    int dr = 0, cap = 0;
    int bad = 0, count[7] = {};
    for (auto &[weights, tables] : groups) {
      set<M> all;
      for (int d = 1; d <= 4; d++) {
        V w1 = weights;
        for (int &h : w1)
          h = h * d % 5;
        if (!groups.count(w1))
          continue;
        for (auto row : groups.at(w1)) {
          M r{};
          for (int h = 0; h < 5; h++)
            r[h] = row[h * d % 5];
          for (int j = 0; j < 5; j++) {
            all.insert(r);
            rotate(r.begin(), r.begin() + 1, r.end());
          }
        }
      }
      for (auto r : all) {
        Game check(angle, weights, r);
      }
      for (auto row : tables) {
        Game A(angle, weights, row);
        int s = 0;
        for (V v : dirs) {
          s = A.prove(v);
          if (s)
            break;
        }
        assert(s);
        dr++;
        cap = max(cap, s);
        for (auto &r : all)
          if (colors(row) != colors(r)) {
            int k = verify(A, row, r);
            if (k < 0)
              bad++;
            else
              count[k]++;
          }
      }
    }
    cout << angle << " tables " << n << " weights " << groups.size()
         << " frozen " << dr << " steps <= " << cap << " ranks >= 4/5/6 "
         << count[4] << " " << count[5] << " " << count[6] << " exceptions "
         << bad << endl;
    assert(!bad);
  }
}
