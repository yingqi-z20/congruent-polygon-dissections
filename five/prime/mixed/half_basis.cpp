// Exact polynomial-basis sweep over F_2 for the two semicircles.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <stdexcept>
#include <utility>
using namespace std;
using U = uint64_t;
// See 模二递推.md. The first basis column leads in the top row,
// the second leads in the bottom row (also in a tie).
int h, k, a, b, d;
using J = long long;
J total = 0, groups = 0, tried = 0, both = 0, visits = 0;
void ck(bool x) {
  if (!x)
    throw logic_error("invalid basis calculation");
}
constexpr int MAXH = 3200;
struct Bits {
  static constexpr int W = (2 * MAXH + 63) / 64 + 1;
  // len = degree+1. Words above the current polynomial are zero.
  int len = 0;
  U x[W]{};
  int size() const { return (len + 63) >> 6; }
  int one() const { return x[0] & 1; }
  void trim(int l) {
    int z = (l + 63) >> 6;
    while (z && !x[z - 1])
      --z;
    len = z ? 64 * z - __builtin_clzll(x[z - 1]) : 0;
  }
  void mono(int i) {
    ck(0 <= i && i < 64 * W);
    x[i >> 6] ^= U(1) << (i & 63);
    trim(max(len, i + 1));
  }
  void add(const Bits &y, int j = 0) {
    if (!y.len)
      return;
    ck(j >= 0 && this != &y && y.len + j <= 64 * (W - 1));
    int l = max(len, y.len + j), n = y.size(), w = j >> 6;
    int t = j & 63;
    if (t) {
      U temp = 0;
      for (int i = 0; i < n; i++) {
        U u = y.x[i];
        x[w + i] ^= (u << t) | temp;
        temp = u >> (64 - t);
      }
      x[w + n] ^= temp;
    } else
      for (int i = 0; i < n; i++)
        x[w + i] ^= y.x[i];
    trim(l);
  }
  void down() {
    ck(!one());
    if (!len)
      return;
    int n = size();
    for (int j = 0; j < n; j++)
      x[j] = (x[j] >> 1) | (x[j + 1] << 63);
    --len;
  }
  void up() {
    if (!len)
      return;
    int n = (len >> 6) + 1;
    for (int j = n - 1; j > 0; j--)
      x[j] = (x[j] << 1) | (x[j - 1] >> 63);
    x[0] <<= 1;
    ++len;
  }
  int get(int pos) const {
    return pos >= 0 && pos < len ? (x[pos >> 6] >> (pos & 63)) & 1 : 0;
  }
  U range(int i) const {
    if (i >= len || i <= -64)
      return 0;
    if (i < 0)
      return x[0] << (-i);
    int n = i >> 6, t = i & 63;
    return t ? ((x[n] >> t) | (x[n + 1] << (64 - t))) : x[n];
  }
  Bits quotient(const Bits &g) const {
    ck(g.len);
    Bits r = *this, y;
    while (r.len >= g.len) {
      int j = r.len - g.len;
      y.mono(j);
      r.add(g, j);
    }
    ck(!r.len);
    return y;
  }
};
struct Col {
  Bits c, t;
  int len() const { return max(c.len, t.len); }
  int lead() const { return c.len > t.len ? 0 : 1; }
  void add(const Col &v, int j = 0) {
    c.add(v.c, j);
    t.add(v.t, j);
  }
  void timesF() { // F = (1+Z) sum of Z^{3i} with 0<=3i<h.
    Col src = *this;
    for (int i = 0; i < h; i += 3) {
      if (i)
        add(src, i);
      add(src, i + 1);
    }
  }
};
int mod(int z) {
  int r = z % h;
  return r < 0 ? r + h : r;
}
struct View {
  const Col *u;
  const Col *v;
  const Col *w; // U + V + ZW
  U C(int i) const {
    return (u ? u->c.range(i) : 0) ^ (v ? v->c.range(i) : 0) ^
           (w ? w->c.range(i - 1) : 0);
  }
  U D(int i) const {
    return (u ? u->t.range(i) : 0) ^ (v ? v->t.range(i) : 0) ^
           (w ? w->t.range(i - 1) : 0);
  }
  U cyc(int i) const {
    if (i >= h)
      return D(i - h);
    return D(i) | (i + 64 > h ? D(i - h) : 0);
  }
  // In a mod-two solution, both integer row sums agree and are Boolean
  // iff none of the within-row pairs collide.
  bool ok() const {
    visits++;
    int g = min(a + b, h - a - b), j = mod(d + a), l = mod(d - b);
    for (int i = 0; i <= k; i += 64) {
      U c = C(i), t = D(i);
      if ((c & C(i + g)) | (t & D(i + g)) | (c & cyc(i + j)) | (c & cyc(i + l)))
        return false;
    }
    return true;
  }
  void print(int sign) const {
    auto P = [&](int i) -> int {
      return sign == 1 ? (C(i) & 1) : (D(mod(-i)) & 1);
    };
    auto M = [&](int i) -> int {
      return sign == 1 ? (D(mod(i + d)) & 1) : (C(mod(-i - d)) & 1);
    };
    ck(P(0));
    int n = 0;
    for (int i = 0; i < h; i++) {
      int L = P(mod(i - a)) + P(mod(i + b)) + M(i);
      int R = M(mod(i + a)) + M(mod(i - b)) + P(i);
      ck(L == R && L <= 1);
      if (P(i))
        ck(mod(i * sign) < k);
      if (M(i))
        ck(mod(sign * (i + d + (sign < 0))) < k);
      n += M(i) + P(i);
    }
    printf(" %d", n);
    for (int i = 0; i < h; i++) {
      if (P(i))
        printf(" %d", 2 * i);
      if (M(i))
        printf(" %d", 2 * i + 1);
    }
  }
};
struct Sweep {
  Col *u, *v, X, Y;
  void reduce() {
    while (u->lead() == v->lead()) {
      if (u->len() < v->len())
        swap(u, v);
      ck(v->len() > 0);
      u->add(*v, u->len() - v->len());
    }
    if (u->lead())
      swap(u, v);
    ck(u->c.len + v->t.len == h &&
       ((u->c.one() & v->t.one()) ^ (v->c.one() & u->t.one())));
  }
  Sweep() {
    Bits L, M;
    L.mono(a + b);
    L.mono(b);
    L.mono(0);
    M.mono(a + b);
    M.mono(a);
    M.mono(0);
    Bits c = L, t = M;
    Col z, w;
    z.c.mono(0);
    w.t.mono(0);
    while (t.len) {
      if (c.len < t.len) {
        swap(c, t);
        swap(z, w);
      } else {
        int j = c.len - t.len;
        c.add(t, j);
        z.add(w, j);
      }
    }
    X.c = M.quotient(c);
    X.t = L.quotient(c);
    Y = z;
    Y.timesF();
    u = &X;
    v = &Y;
    reduce();
  }
  // Check the congruence directly at d=b-a, including after a full turn.
  void checkBasis() const {
    for (const Col *f : {u, v}) {
      Bits data;
      for (int j : {0, b, a + b})
        data.add(f->c, j);
      for (int j : {0, a, a + b})
        data.add(f->t, j);
      ck(data.len <= 2 * h);
      for (int j = 0; j < h; j += 64) {
        U val = data.range(j) ^ data.range(j + h);
        if (h - j < 64)
          val &= (U(1) << (h - j)) - 1;
        ck(!val);
      }
    }
  }
  // Raise d by one. Keep one first entry with constant one, cancel
  // the other constant before dividing that transformed column by Z.
  void next() {
    Col *p = u, *q = v;
    if (!p->c.one() || (q->c.one() && p->len() > q->len()))
      swap(p, q);
    if (q->c.one())
      q->add(*p);
    q->c.down();
    p->t.up();
    reduce();
  }
  // Search C(0)=1, deg C,D < k for the positive endpoint.
  // For the other endpoint (C,D)=(ZS,Q), the constant must be
  // (0,1), deg C <= k, deg D < k. No combined enumeration is needed.
  void test() {
    int x = u->c.len - k;
    if (x != 0 && x != 1)
      return;
    tried++;
    int m = u->c.one(), n = v->c.one();
    if (!n && x == 1)
      return;

    // The negative column has constant term (0,1) in the common coordinates.
    View neg{n ? u : nullptr, m ? v : nullptr, nullptr};
    View pos{nullptr, nullptr, nullptr};
    if (!x) {
      pos.u = m ? u : nullptr;
      pos.v = m ? nullptr : v;
      if (!pos.ok()) {
        pos.u = (m ^ n) ? u : nullptr;
        pos.v = v;
        if (!pos.ok())
          return;
      }
    } else {
      pos.v = v;
      if (!pos.ok()) {
        pos.w = v;
        if (!pos.ok())
          return;
      }
    }

    if (!neg.ok()) {
      neg.w = x ? v : u;
      if (!neg.ok())
        return;
    }
    both++;
    printf("%d %d %d %d", h, a, b, d);
    pos.print(1);
    neg.print(-1);
    puts("");
    fflush(stdout);
  }
};
int main(int argc, char **argv) {
  ck(argc == 3);
  int low = atoi(argv[1]), stop = atoi(argv[2]);
  ck(18 <= low && low % 6 == 0 && low <= stop && stop <= MAXH);
  for (h = low; h <= stop; h += 6) {
    k = h / 2;
    J prior = both;
    for (a = 1; a < k; a += 2)
      if (a % 3)
        for (b = a + 6; a + b < h; b += 6)
          if (gcd(h, gcd(a, b)) == 1 && 3 * (a + b) % h) {
            ++groups;
            total += h;
            Sweep s;
            s.checkBasis();
            d = b - a;
            for (int i = 0; i < h; i++) {
              s.test();
              s.next();
              if (++d == h)
                d = 0;
            }
            s.checkBasis();
          }
    fprintf(stderr,
            "h %d pass %lld total %lld open 0 groups %lld cases %lld calls "
            "%lld visits %lld limits 0\n",
            h, both - prior, both, groups, total, tried, visits);
  }
}
