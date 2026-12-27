
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <limits>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using U = uint64_t;
using V = array<int, 10>;
U ones = 0;
U rem(U x) {
  U b = (x + ones) & (ones << 3);
  return x - b + (b >> 3);
}
U mod7(U x) {
  U mask = 7 * ones;
  return rem((x & mask) + ((x >> 3) & mask));
}
U rng = 79;
int random7() {
  rng ^= rng << 13;
  rng ^= rng >> 7;
  rng ^= rng << 17;
  return rng % 7;
}
struct Key {
  U a, b;
};
struct Node {
  U a, b;
  int t, w, n;
};
vector<Key> gen(int m, const string &p) {
  rng = 79;
  int r = (int)p.size() - 1;
  vector<V> M(m);
  for (int i = 0; i < r; i++)
    for (int j = 0; j < 10; j++)
      M[i][j] = random7();
  for (int i = r; i < m; i++) {
    V v{};
    for (int d = 0; d < r; d++) {
      int b = (7 - (p[d] - '0')) % 7;
      for (int j = 0; j < 10; j++)
        v[j] += b * M[i - r + d][j];
    }
    for (int j = 0; j < 10; j++)
      M[i][j] = v[j] % 7;
  }
  vector<Key> w(m);
  for (int i = 0; i < m; i++) {
    Key k{0, 0};
    for (int j = 0; j < 5; j++) {
      k.a |= U(M[i][j]) << (6 * j);
      k.a |= U(M[(m - i) % m][j]) << (6 * j + 30);
      k.b |= U(M[i][j + 5]) << (6 * j);
      k.b |= U(M[(m - i) % m][j + 5]) << (6 * j + 30);
    }
    w[i] = k;
  }
  return w;
}
int solve(int m, const string &p) {
  auto A = gen(m, p);
  vector<int> units, H;
  for (int i = 1; i < m; i++)
    if (gcd(i, m) == 1)
      units.push_back(i);
  int s = 1;
  do {
    H.push_back(s);
    H.push_back(m - s);
    s = s * 7 % m;
  } while (s != 1 && s != m - 1);
  vector<int> canon(m, m), reps;
  for (int t = 1; t < m; t++) {
    for (int h : H)
      canon[t] = min(canon[t], h * t % m);
    if (canon[t] == t)
      reps.push_back(t);
  }
  int entries = 0;
  for (int t : reps)
    for (int w = 0; w < m; w++)
      if (canon[w] >= t && canon[(w - t + m) % m] >= t)
        entries++;
  int cap = 8;
  while (cap < entries)
    cap *= 2;
  vector<int> head(cap, -1);
  vector<Node> b;
  b.reserve(entries);
  auto index = [cap](U x) {
    return int((x * 0x9E3779B97F4A7C15ULL >> 24) & (cap - 1));
  };
  for (int t : reps)
    for (int w = 0; w < m; w++) {
      if (canon[w] < t || canon[(w - t + m) % m] < t)
        continue;
      U q = mod7(ones * 21 - A[0].a - A[t].a - A[w].a);
      U r = mod7(ones * 21 - A[0].b - A[t].b - A[w].b);
      int j = index(q);
      b.push_back({q, r, t, w, head[j]});
      head[j] = int(b.size()) - 1;
    }
  int out = 0;
  for (int i = 0; i < m; i++)
    for (int j = i; j < m; j++) {
      U q = rem(A[i].a + A[j].a);
      for (int h = head[index(q)]; h >= 0; h = b[h].n) {
        auto &u = b[h];
        if (u.a != q || u.w > i || u.b != rem(A[i].b + A[j].b))
          continue;
        if (gcd(gcd(gcd(u.t, u.w), gcd(i, j)), m) > 1)
          continue;
        int c = 0;
        for (int v : units) {
          U a = A[0].a, b = A[0].b;
          for (int x : {u.t, u.w, i, j}) {
            a += A[x * v % m].a;
            b += A[x * v % m].b;
          }
          if (!mod7(a) && !mod7(b))
            c++;
        }
        out = max(out, c);
      }
    }
  return out;
}
int main() {
  ios::sync_with_stdio(false);
  for (int i = 0; i < 10; i++)
    ones |= U(1) << (6 * i);
  int m;
  string s;
  while (cin >> m >> s) {
    assert(m <= 20000 && 1 < int(s.size()) && int(s.size()) <= m &&
           s.back() == '1');
    cout << m << " " << solve(m, s) << endl;
  }
}
