// One side of the lifted orbit. See 外沿闭路.md for the relaxation at
// the last bit and the two separate tests of closed walks.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <tuple>
#include <utility>
#include <vector>
using namespace std;
static void check(bool x) {
  if (!x)
    throw runtime_error("bad parameter or failed invariant");
}

struct Frontier {
  int p, A, B, width, N, D, block, lo, len;
  vector<vector<int>> edge;
  vector<int> zeros, mark, banned, low, num, part, stack;
  vector<pair<int, int>> xy;
  int tick = 0, tag = 0;
  int mod(int k) const {
    k %= p;
    return k < 0 ? k + p : k;
  }
  int label(int v) const { return v / block; }
  int index(int k, int m) const {
    check((m & 1) && m > 0 && m < 2 * block);
    return mod(k) * block + (m >> 1);
  }
  Frontier(int p, int A, int B, int w, int gap)
      : p(p), A(A), B(B), width(w), N(0), D(A + B) {
    check(11 <= p && p <= 511 && gcd(p, 6) == 1 && 0 <= A && A < B && B < p &&
          D < p);
    check(2 <= w && w <= 10 && w < p && gcd(D, p) == 1);
    block = 1 << (w - 1);
    N = p * block;
    check(N <= 30000);
    edge.resize(N);
    zeros.resize(N);
    check(0 <= gap && gap < p);
    banned.resize(N);
    mark.resize(N * 6);
    low.resize(N);
    num.resize(N);
    part.resize(N);
    xy.resize(N);
    for (int k = 0; k < p; k++)
      for (int m = 1; m < 2 * block; m += 2) {
        int u = index(k, m);
        for (int i = 0; i < w; i++)
          if (m >> i & 1) {
            int r = mod(k - i * D);
            if (!r)
              ++zeros[u];
            else if (r <= gap)
              banned[u] = 1;
          }
        check(zeros[u] <= 1);
      }
  }
  bool allowed(int q) const { return mod(q - lo) < len; }
  void expand(int u, int m, int i, int next) {
    int k = label(u);
    if (i >= width) {
      int shift = !(next & 1);
      int t = (next >> shift) & (2 * block - 1);
      edge[u].push_back(index(k + A - shift * D, t));
      // A singleton just outside the lower window may occupy the
      // last visible site upstairs if the previous pair did not.
      if (shift && i == width && !(t & block))
        edge[u].push_back(index(k - B, t | block));
      return;
    }
    if (!(m >> i & 1)) {
      expand(u, m, i + 1, next);
      return;
    }
    if (allowed(k - i * D) && !(next >> i & 3))
      expand(u, m, i + 1, next | (3 << i));
    if (allowed(B - k + i * D) && (i + 1 == width || (m >> (i + 1) & 1)) &&
        !(next >> (i + 1) & 1))
      expand(u, m, i + 2, next | (2 << i));
  }
  int step(int u, int v) const {
    int dx = mod(label(v) - label(u));
    check(dx == A || dx == p - B);
    return dx == A ? 1 : -1;
  }
  // Check walks with just one visit to a marked state.
  bool one(int root) {
    check(zeros[root]);
    vector<int> q{6 * root};
    for (size_t i = 0; i < q.size(); i++) {
      int u = q[i] / 6;
      for (int v : edge[u]) {
        int r = (q[i] % 6 + 6 + step(u, v)) % 6;
        if (zeros[v]) {
          if (!r && v == root)
            return true;
        } else if (mark[6 * v + r] != root + 1) {
          mark[6 * v + r] = root + 1;
          q.push_back(6 * v + r);
        }
      }
    }
    return false;
  }
  // Potentials in a strongly connected component. A nonzero discrepancy
  // gives a direction. Every closed walk has sum parallel to it if all
  // discrepancies do. The primitive direction must agree modulo six.
  bool possible(int root, int size) {
    int m = 0, n = 0;
    vector<int> q{root};
    xy[root] = {0, 0};
    for (size_t i = 0; i < q.size(); i++) {
      int u = q[i];
      for (int v : edge[u])
        if (part[v] == tag) {
          auto [a, b] = xy[u];
          if (step(u, v) == 1)
            ++a;
          else
            ++b;
          if (xy[v].first < 0) {
            xy[v] = {a, b};
            q.push_back(v);
          } else {
            a -= xy[v].first;
            b -= xy[v].second;
            if (!a && !b)
              continue;
            if (!m && !n) {
              int g = gcd(a, b);
              if (a < 0)
                g = -g;
              m = a / g;
              n = b / g;
            } else if (1LL * m * b != 1LL * n * a)
              return true;
          }
        }
    }
    check(int(q.size()) == size);
    return m > 0 && n > 0 && (m - n) % 6 == 0;
  }
  bool visit(int u) {
    num[u] = low[u] = ++tick;
    stack.push_back(u);
    for (int v : edge[u])
      if (!zeros[v]) {
        if (!num[v]) {
          if (visit(v))
            return true;
          low[u] = min(low[u], low[v]);
        } else if (!part[v])
          low[u] = min(low[u], num[v]);
      }
    if (num[u] == low[u]) {
      ++tag;
      int size = 0;
      for (;;) {
        int v = stack.back();
        stack.pop_back();
        ++size;
        part[v] = tag;
        xy[v] = {-1, -1};
        if (v == u)
          break;
      }
      if (possible(u, size))
        return true;
    }
    return false;
  }
  // A false return is the only outcome used to exclude an interval.
  bool may(int L, int count) {
    check(0 <= L && L < p && 1 <= count && count <= p);
    lo = L;
    len = count;
    tick = tag = 0;
    stack.clear();
    fill(mark.begin(), mark.end(), 0);
    fill(num.begin(), num.end(), 0);
    fill(part.begin(), part.end(), 0);
    for (int u = 0; u < N; u++) {
      edge[u].clear();
      if (!banned[u])
        expand(u, 2 * (u % block) + 1, 0, 0);
    }
    for (int u = 0; u < N; u++)
      if (!zeros[u] && !num[u] && visit(u))
        return true;
    for (int u = 0; u < N; u++)
      if (zeros[u] && !edge[u].empty() && one(u))
        return true;
    return false;
  }
};
int main(int argc, char **argv) {
  check(argc == 3 || argc == 4);
  int p = atoi(argv[1]), w = atoi(argv[2]);
  int a, b;
  while (cin >> a >> b) {
    Frontier v(p, a, b, w, argc == 4 ? atoi(argv[3]) : 0);
    cout << a << ' ' << b;
    for (int l = 0; l < p; l++) {
      int bad = 0, ok = p + 1;
      while (ok - bad > 1) {
        int m = (ok + bad) / 2;
        if (v.may(l, m))
          ok = m;
        else
          bad = m;
      }
      if (bad)
        check(!v.may(l, bad));
      cout << " " << bad;
    }
    cout << endl;
  }
  check(cin.eof());
}
