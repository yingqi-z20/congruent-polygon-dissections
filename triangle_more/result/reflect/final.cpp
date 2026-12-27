
// candidate d (7-free) and thresholds for n=4,5,6.
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <numeric>
#include <string>
#include <unordered_map>
#include <vector>
#ifdef NDEBUG
#error Keep assertions
#endif
using namespace std;
constexpr int MAX = 1800;
int m, ph, nf;
struct Factor {
  int weight;
  uint64_t a[MAX];
};
Factor factors[MAX];
int g[MAX];
vector<int> unit_shift[MAX];
struct Word {
  array<int, 6> a{};
  int n = 0, div = 0;
  vector<uint64_t> hashes;
  void prepare() {
    div = m;
    for (int i = 0; i < n; i++)
      div = gcd(div, a[i]);
    int d[36], r = 0;
    for (int i = 0; i < n; i++)
      for (int j = 0; j < n; j++)
        d[r++] = (a[i] - a[j] + m) % m;
    hashes.resize(nf);
    for (int k = 0; k < nf; k++) {
      uint64_t y = 0;
      for (int i = 0; i < r; i++)
        y += factors[k].a[d[i]];
      uint64_t v = 0;
      for (int i = 0; i < 8; i++)
        v |= (((y >> (8 * i)) & 255) % 7) << (8 * i);
      hashes[k] = v;
    }
  }
  bool smaller(int x, int k) const {
    array<int, 6> b{};
    for (int i = 0; i < n; i++)
      b[i] = ((a[i] - x + m) * k) % m;
    sort(b.begin(), b.begin() + n);
    return lexicographical_compare(b.begin(), b.begin() + n, a.begin(),
                                   a.begin() + n);
  }
  bool canonical(int k) const {
    if (k == n)
      return true;
    int d = a[k];
    for (int i = 0; i < n;) {
      int j = i + 1;
      while (j < n && a[i] == a[j])
        j++;
      if (j - i > k)
        return false;
      if (j - i == k)
        for (int r = 0; r < n; r++)
          if (a[r] != a[i]) {
            int v = (a[r] - a[i] + m) % m;
            if (g[v] < d)
              return false;
            if (g[v] == d)
              for (int u : unit_shift[v])
                if (smaller(a[i], u))
                  return false;
          }
      i = j;
    }
    return true;
  }
};
vector<Word> right_words;
vector<unordered_map<uint64_t, vector<int>>> buckets;
long long tested = 0, leftcount = 0;
void compare(Word &w) {
  w.prepare();
  leftcount++;
  for (int b = 0; b < (int)buckets.size(); b++) {
    auto it = buckets[b].find(w.hashes[b]);
    if (it == buckets[b].end())
      continue;
    for (int id : it->second) {
      auto &v = right_words[id];
      if (gcd(w.div, v.div) > 1)
        continue;
      int remain = m;
      for (int j = 0; j < nf && remain >= ph; j++)
        if (w.hashes[j] != v.hashes[j])
          remain -= factors[j].weight;
      if (remain < ph)
        continue;
      bool dup = false;
      for (int j = 0; j < b; j++)
        if (w.hashes[j] == v.hashes[j])
          dup = true;
      if (dup)
        continue;
      printf("%d", w.n);
      for (int i = 0; i < w.n; i++)
        printf(" %d", w.a[i]);
      for (int i = 0; i < v.n; i++)
        printf(" %d", v.a[i]);
      puts("");
      tested++;
    }
  }
}
void right(Word &w, int i) {
  if (i == w.n) {
    for (int j = 1; j < w.n; j++)
      if (w.smaller(w.a[j], 1))
        return;
    w.prepare();
    for (int b = 0; b < (int)buckets.size(); b++)
      buckets[b][w.hashes[b]].push_back((int)right_words.size());
    right_words.push_back(w);
    return;
  }
  for (int x = w.a[i - 1]; x < m; x++) {
    w.a[i] = x;
    right(w, i + 1);
  }
}
// For a prefix of five positions, test small arcs after multiplication by k.
// A sixth position must avoid each arc containing the first five positions.
// If n=5, the free sixth variable is the difference of the two opposite-hand
// positions, so short arcs instead forbid all short centered differences.
constexpr int SZ = 800;
static constexpr int W = 64;
using U = uint64_t;
using Mask = bitset<SZ>;
constexpr int GRID = 8, LIM = SZ * (GRID + 1);
U arcs[SZ][(LIM + W - 1) / W];
int count_arcs;
Mask forbidden[LIM], all;
void precompute(int n) {
  count_arcs = 0;
  all.reset();
  if (n == 4)
    return;
  for (int i = 0; i < m; i++)
    all[i] = true;
  const int h = (ph - 1) / 2;
  for (int k = 1; 2 * k <= m; k++) {
    if (m / gcd(m, k) <= 16)
      continue;
    for (int j = 0; j <= GRID; j++) {
      int a = count_arcs++;
      int l = h * j / GRID;
      forbidden[a].reset();
      for (int x = 0; x < m; x++) {
        int v = k * x % m;
        bool in = (v + l) % m <= h;
        U bit = U(1) << (a % W);
        if (in)
          arcs[x][a / W] |= bit;
        else
          arcs[x][a / W] &= ~bit;
        if (n == 6 ? in : min(v, m - v) <= h)
          forbidden[a][x] = true;
      }
    }
  }
}
Mask allowed(const Word &w) {
  Mask out = all;
  for (int b = 0; b * W < count_arcs; b++) {
    U q = arcs[w.a[1]][b] & arcs[w.a[2]][b] & arcs[w.a[3]][b] & arcs[w.a[4]][b];
    while (q) {
      int a = b * W + __builtin_ctzll(q);
      if (a >= count_arcs)
        break;
      out &= ~forbidden[a];
      if (out.none())
        return out;
      q &= q - 1;
    }
  }
  return out;
}
void left(Word &w, int k, int i) {
  int n = w.n;
  w.n = i;
  bool can = w.canonical(k);
  w.n = n;
  if (!can)
    return;
  Mask ok;
  if (i == 5) {
    ok = allowed(w);
    if (ok.none())
      return;
  }
  if (i == n) {
    compare(w);
    return;
  }
  for (int x = w.a[i - 1]; x < m; x++) {
    if (g[x] < w.a[k] || x == w.a[i - k])
      continue;
    if (i == 5 && !ok[x])
      continue;
    w.a[i] = x;
    left(w, k, i + 1);
  }
}
int main() {
  int req[7];
  assert(cin >> m >> nf >> req[4] >> req[5] >> req[6]);
  assert(2 <= m && m <= SZ && m < MAX && nf <= m);
  int total = 0;
  for (int i = 0; i < nf; i++) {
    assert(cin >> factors[i].weight);
    total += factors[i].weight;
    for (int j = 0; j < m; j++)
      assert(cin >> factors[i].a[j]);
  }
  assert(total == m);
  for (int i = 0; i < m; i++) {
    g[i] = gcd(i, m);
    for (int j = 1; j < m; j++)
      if (gcd(j, m) == 1 && (i * j) % m == g[i])
        unit_shift[i].push_back(j);
  }
  for (int n = 4; n <= 6; n++) {
    ph = req[n];
    if (ph > m)
      continue;
    assert(ph >= 1);
    precompute(n);
    int t = 0, rem = m;
    while (rem >= ph)
      rem -= factors[t++].weight;
    buckets.clear();
    buckets.resize(t);
    tested = leftcount = 0;
    right_words.clear();
    Word v;
    v.n = 7 - n;
    right(v, 1);
    for (int k = 1; k <= n; k++) {
      Word w;
      w.n = n;
      if (k == n)
        compare(w);
      else
        for (int d = 1; d < m; d++)
          if (m % d == 0) {
            w.a[k] = d;
            left(w, k, k + 1);
          }
    }
    fprintf(stderr, "%d %lld %lld ", n, leftcount, tested);
  }
}
