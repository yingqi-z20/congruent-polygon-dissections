// Cross-check the 29-gon table from the two row equations, independently
// of the recursive tiling, Tarjan search and cycle-rank test in frontier.cpp.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
constexpr int p = 29, w = 8, bits = 1 << w, N = p * (bits / 2);
struct Move {
  int lower, upper, P, M, step;
};
vector<Move> moves;
int mod(int k) {
  k %= p;
  return k < 0 ? k + p : k;
}
void build() {
  // Columns on the lower layer start at j=0, columns on the upper layer
  // at j=1. At j=w, an unobserved P_w may contribute to the upper row.
  for (int P = 0; P < 2 * bits; P++)
    for (int M = 0; M < 2 * bits; M += 2) {
      if ((M & (M >> 1)) || (P & (M | (M >> 1))))
        continue;
      if ((P & (P << 1)) || (M & (P | (P << 1))))
        continue;
      int a = P | M | (M >> 1), b = P | (P << 1) | M;
      if (!(a & 1))
        continue;
      int e = 1 - (b & 1);
      assert(b >> e & 1);
      if (!e && (P & bits))
        continue;
      moves.push_back({a % bits, (b >> e) % bits, P % bits, M >> 1, 1 - 2 * e});
    }
}
struct Test {
  struct Pair {
    int v, e;
  };
  array<vector<Pair>, N> out, in;
  array<unsigned char, N> marked, seen, res;
  array<int, N> col, distance;
  vector<int> order;
  int comps = 0, cycles = 0, arcs = 0;
  int id(int k, int x) { return p * (x / 2) + mod(k); }
  void dfs(int u) {
    seen[u] = 1;
    for (auto [v, e] : out[u])
      if (!seen[v] && !marked[v])
        dfs(v);
    order.push_back(u);
  }
  void verify(int A, int B, int L, int h, int gap) {
    int D = A + B;
    order.clear();
    for (int u = 0; u < N; u++) {
      out[u].clear();
      in[u].clear();
      col[u] = marked[u] = seen[u] = 0;
    }
    for (int k = 0; k < p; k++) {
      int F = 0, G = 0, Z = 0, banned = 0;
      for (int j = 0; j < w; j++) {
        int s = mod(k - j * D);
        F |= (mod(s - L) >= h) << j;
        G |= (mod(B - s - L) >= h) << j;
        Z |= (!s) << j;
        banned |= (s > 0 && s <= gap) << j;
      }
      for (int x = 1; x < bits; x += 2)
        marked[id(k, x)] = !!(x & Z);
      for (auto m : moves)
        if (!(m.P & F) && !(m.M & G) && !(m.lower & banned)) {
          int u = id(k, m.lower), v = id(k + (m.step > 0 ? A : -B), m.upper);
          out[u].push_back({v, m.step});
          in[v].push_back({u, m.step});
          arcs++;
        }
    }
    for (int u = 0; u < N; u++)
      if (!seen[u] && !marked[u])
        dfs(u);
    reverse(order.begin(), order.end());
    vector<int> q;
    for (int root : order)
      if (!col[root]) {
        ++comps;
        q.assign(1, root);
        col[root] = comps;
        for (size_t i = 0; i < q.size(); i++)
          for (auto [v, e] : in[q[i]])
            if (!col[v] && !marked[v]) {
              col[v] = comps;
              q.push_back(v);
            }
        if (q.size() == 1) {
          for (auto [v, e] : out[root])
            assert(v != root);
          continue;
        }
        ++cycles;
        // First obtain a single cycle by repeatedly taking an internal edge.
        for (int v : q)
          distance[v] = -1;
        int u = root, n = 0, m = 0;
        while (distance[u] < 0) {
          distance[u] = n * N + m;
          int old = u;
          for (auto [v, e] : out[u])
            if (col[v] == comps) {
              if (e > 0)
                ++m;
              else
                ++n;
              u = v;
              break;
            }
          assert(old != u);
        }
        n -= distance[u] / N;
        m -= distance[u] % N;
        int d = gcd(m, n);
        assert(d && (!m || !n || ((m - n) / d) % 6));
        // Assign +n to one type of edge, -m to the other. The resulting
        // sum is zero on every cycle exactly when it is a potential.
        for (int v : q)
          distance[v] = 1000000000;
        q.assign(1, root);
        distance[root] = 0;
        for (size_t i = 0; i < q.size(); i++) {
          u = q[i];
          for (auto [v, e] : out[u])
            if (col[v] == comps) {
              int value = distance[u] + (e > 0 ? n : -m);
              if (distance[v] == 1000000000) {
                distance[v] = value;
                q.push_back(v);
              }
              assert(distance[v] == value);
            }
        }
      }
    // Propagate the attainable residues backwards without crossing
    // another marked vertex.
    for (int root = 0; root < N; root++)
      if (marked[root] && !out[root].empty() && !in[root].empty()) {
        q.assign(1, root);
        res.fill(0);
        res[root] = 1;
        for (size_t i = 0; i < q.size(); i++)
          for (auto [v, e] : in[q[i]]) {
            int a = res[q[i]], b = e > 0 ? ((a << 1) & 63) | (a >> 5)
                                         : (a >> 1) | ((a & 1) << 5);
            if (v == root)
              assert(!(b & 1));
            if (!marked[v] && (b & ~res[v])) {
              res[v] |= b;
              q.push_back(v);
            }
          }
      }
  }
};
int main(int argc, char **argv) {
#ifdef NDEBUG
  return 2;
#endif
  assert(argc == 1 || argc == 2);
  int gap = argc == 2 ? stoi(argv[1]) : 0;
  assert(0 <= gap && gap < p);
  build();
  Test t;
  int n = 0, closures = 0;
  for (int a = 1; a < p; a++)
    for (int b = a + 1; b + a < p; b++) {
      int A, B;
      assert(cin >> A >> B);
      assert(A == a && B == b);
      bool full = false;
      for (int l = 0; l < p; l++) {
        int width;
        assert(cin >> width);
        assert(0 < width && width <= p);
        if (width == p)
          full = true;
        if ((A + 2 * B) % p == 0 || (2 * A + B) % p == 0)
          assert(width == p);
        t.verify(A, B, l, width, gap);
        n++;
      }
      closures += full;
    }
  string s;
  assert(!(cin >> s) && cin.eof());
  cout << "moves " << moves.size() << " intervals " << n << " full " << closures
       << " edges " << t.arcs << " cyclic components " << t.cycles << '\n';
}
