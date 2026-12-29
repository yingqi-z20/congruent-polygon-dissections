// Sample verification of the lifted polynomial and counting formulas.
// Only extend rows forced by a selected column, so this does not claim to
// enumerate all unions of connected components.
#include "cyclic.hpp"
#include <cstdlib>
#include "flow_check.hpp"
static FlowCheck flow;

struct Stats {
  I cases = 0, nodes = 0, solutions = 0, large = 0, mod_d = 0, cross0 = 0,
    cross1 = 0, both = 0, midpoint = 0, hex = 0, det = 0;
  void report(int last) const {
    cout << "through " << last << " triples " << cases << " nodes " << nodes
         << " solutions " << solutions << " large_gap " << large << " residue "
         << mod_d << " cross0 " << cross0 << " cross1 " << cross1 << " both "
         << both << " midpoint " << midpoint << " hex " << hex
         << " determinant " << det << '\n';
  }
};

struct Example : Cyclic {
  Stats &stats;
  int a, b, c, d, f, w;
  vector<int> sel;
  Example(int h, Stats &stats) : Cyclic(h), stats(stats), sel(2 * h) {}
  int p(int i) const { return sel[2 * ((i + h) % h)]; }
  int m(int i) const { return sel[2 * ((i + h) % h) + 1]; }

  void hexagons(const vector<int> &U, const vector<int> &V,
                const vector<int> &T, const vector<int> &S,
                const vector<int> &Q) {
    const int s = U.size();
    vector<int> index(h, -1), counts(3);
    for (int i = 0; i < s; ++i)
      index[V[i]] = i;
    vector<Triple> lengths(s), sigma(s);
    const Triple step{f, -c, -d}, contact{0, 2 * a, a - d};
    vector<int> inv0(s, -1);
    for (int i = 0; i < s; ++i) {
      for (int j = 0; j < 3; ++j) {
        int v = U[i] + contact[j];
        while (true) {
          verify(0 <= v && v < h && m(v));
          if (index[v] >= 0)
            break;
          ++lengths[i][j];
          ++counts[j];
          v += step[j];
          verify(p(v - contact[j]));
        }
        sigma[i][j] = index[v];
        if (!j)
          inv0[index[v]] = i;
      }
    }
    verify(counts[0] == (int)T.size() && counts[1] == (int)S.size() &&
           counts[2] == (int)Q.size());
    for (auto &r : sigma)
      for (int &v : r) {
        v = inv0[v];
        verify(v >= 0);
      }
    for (int i = 0; i < s; ++i) {
      int j = sigma[i][1], k = sigma[i][2];
      verify(sigma[i][0] == i && sigma[j][2] == sigma[k][1]);
      int delta = lengths[k][0] - lengths[j][0];
      verify(lengths[i][1] - lengths[k][1] == delta &&
             lengths[j][2] - lengths[i][2] == delta);
    }
    ++stats.hex;
    vector<int> R(4 * h);
    for (int i : T)
      for (int j : S) {
        ++R[h + i - j];
        --R[h + 2 * a - d + j - i];
      }
    bool nz = false;
    for (int j : R)
      nz |= bool(j);
    stats.det += nz;
    // Ascending exact division, preserving the low coefficients of the
    // quotient.
    int end = R.size();
    for (int period : {2 * a, d}) {
      end -= period;
      for (int i = 0; i < end; ++i)
        R[i + period] += R[i];
      for (int i = end; i < end + period; ++i)
        verify(!R[i]);
    }
  }
  void check() {
    vector<int> P, U, V, T, t, S, r, Q;
    int n = 0, l = 0;
    for (int j = 0; j < h; j++) {
      int row = p(j) + p(j - a) + p(j - b);
      verify(row <= 1 && row == m(j) + m(j + a) + m(j + b));
      if (p(j)) {
        P.push_back(j);
        verify(j <= w);
        int type0 = m(j + a + b), type1 = m(j + b), type2 = m(j + a);
        verify(type0 + type1 + type2 <= 1);
        if (type0) {
          t.push_back(j);
          T.push_back((j + h - f) % h);
          n += j < f;
          verify(m(j) && p(j - f));
        } else if (type1) {
          S.push_back(j);
          r.push_back((j + c) % h);
          l += j + c >= h;
          verify(m(j + 2 * a) && p(j + c));
        } else if (type2) {
          Q.push_back(j);
          verify(m(j + a - d) && p(j + d) && j + d <= w);
        } else {
          U.push_back(j);
          verify(m(j) && m(j + 2 * a) && m(j + a - d));
        }
      }
      if (m(j) && !p(j - a - b) && !p(j - b) && !p(j - a))
        V.push_back(j);
    }
    int k = T.size(), d1 = S.size(), d2 = Q.size(), s = U.size(), N = P.size();
    int x = k - 2 * n, y = d1 - 2 * l, z = d - y + x;
    verify(s > 0 && U.size() == V.size() && s % 3 == 0 && N % 3 == 0);
    verify(s * (h - 4 * N) == 3 * (k * d1 + d1 * d2 + d2 * k));
    verify(2 * a * s == f * x + c * y - (3 * a - d) * n - (3 * a + d) * l);
    verify(s * z == 3 * (n * y - l * x));
    verify(f * k - h * n == (a - d) * s - d * d2);
    vector<int> coeff(h + 2 * a + 1);
    auto add = [&](const vector<int> &X, int shift, int sign) {
      for (int j : X) {
        verify(0 <= j + shift && j + shift < (int)coeff.size());
        coeff[j + shift] += sign;
      }
    };
    auto zero = [&]() {
      for (int v : coeff)
        verify(!v);
    };
    // First check all three star pairings, then the eliminated identity.
    add(V, 0, 1);
    add(U, 0, -1);
    add(t, 0, -1);
    add(T, 0, 1);
    zero();
    add(V, 0, 1);
    add(U, 2 * a, -1);
    add(S, 2 * a, -1);
    add(r, 2 * a, 1);
    zero();
    add(V, 0, 1);
    add(U, a - d, -1);
    add(Q, a - d, -1);
    add(Q, a, 1);
    zero();
    add(P, 0, 1);
    add(P, a, 1);
    add(P, d, -1);
    add(P, a + d, -1);
    add(T, d, 1);
    add(t, 0, -1);
    add(t, a, -1);
    add(t, a + d, 1);
    add(S, 0, -1);
    add(S, a, -1);
    add(S, d, 1);
    add(r, a + d, 1);
    zero();
    ++stats.solutions;
    stats.cross0 += n > 0;
    stats.cross1 += l > 0;
    stats.both += n && l;
    if (!n && !l) {
      verify(k < a && d1 == k + d && 2 * d2 == c - k - 2 * s &&
             2 * N == c + 2 * d + 3 * k);
      verify(gcd(2 * a, h - 3 * a) <= 2);

      auto sum = [](const vector<int> &v) {
        return accumulate(v.begin(), v.end(), I(0));
      };
      auto sq = [](const vector<int> &v) {
        return inner_product(v.begin(), v.end(), v.begin(), I(0));
      };
      I su = sum(U), sv = sum(V);
      verify((sq(U) - sq(V)) * s == (su - sv) * (su + sv));
      verify(s * (2 * sum(T) + k * f) == k * (su + sv));
      verify(s * (2 * sum(S) + d1 * b) == d1 * (su + sv));
      verify(s * (2 * sum(Q) + d2 * a) == d2 * (su + sv));
      I sumM = sv + sum(T) + sum(S) + d1 * b + sum(Q) + d2 * a;
      verify(s * (sum(P) + sumM) == N * (su + sv));
      verify(2 * k < a - d);
      ++stats.midpoint;
      vector<int> residue(d);
      for (int j : S)
        ++residue[(j + a) % d];
      for (int j : T)
        --residue[j % d];
      for (int v : residue)
        verify(v == 1);
      if (h <= 300) {
        hexagons(U, V, T, S, Q);
        flow.verify_sample(h,a,b,P,V,S,T);
      }
    }
    if (P.back() < h - f) {
      verify(!n && !l);
      ++stats.large;
      if (11 * a <= h) {
        for (int j = 4 * a; j < f; j++)
          verify(p(j) + p(j - a) == 1);
        ++stats.mod_d;
      }
    }
    if (11 * a <= h && 2 * P.back() <= h + 3 * (a + d)) {
      verify(x >= 0 && y >= 0 && x + y >= max(n, l) && n <= 2 * d + 1);
      if (c >= 7 * a + d) {
        int count = 0;
        for (int j = 7 * a; j < c; j++) {
          int q = p(j) + p(j - a);
          if (j < 7 * a + d)
            count += q;
          else
            verify(q == p(j - d) + p(j - a - d));
        }
        verify(count == d - z);
      }
    }
  }
  void branch() {
    ++stats.nodes;
    int best = 4, idx = -1;
    for (int i = size - 1; i >= 0; i--) {
      int j = need[i];
      if (st[j] == 1 && deg[j] < best) {
        idx = j;
        best = deg[j];
        if (best == 1)
          break;
      }
    }
    if (idx < 0) {
      check();
      return;
    }
    size_t base = log.size();
    for (int u : rows[idx])
      if (!off[u]) {
        if (take(u)) {
          sel[u] = 1;
          branch();
          sel[u] = 0;
        }
        undo(base);
      }
  }
  void sample(int A, int B, bool allow_crossings) {
    a = A;
    b = B;
    c = b - 2 * a;
    d = h + a - 2 * b;
    f = c + d;
    verify(0 < d && d < a && c > 0 && f == c + d);
    w = allow_crossings ? (h + 3 * (a + d)) / 2 : h - max(f, 2 * a) - 1;
    verify(w + 2 * a < h);
    ++stats.cases;
    setup(a, b);
    start();
    for (int i = w + 1; i < h; i++)
      if (!cut(2 * i))
        return;
    sel[0] = 1;
    if (take(0))
      branch();
  }
};

void run(int last, bool allow_crossings, bool wide = false) {
  Stats stats;
  for (int h = 9; h <= last; h += 3) {
    Example e(h, stats);
    for (int a = 1; (allow_crossings ? 15 : wide ? 3 : 7) * a <= h; a++)
      if (a % 3 && (!wide || 7 * a > h))
        for (int b = h / 2 + 1; 2 * b < h + a; b++)
          if (b > 2 * a && (a + b) % 3 == 0 && gcd(gcd(a, b), h) == 1)
            e.sample(a, b, allow_crossings);
  }
  stats.report(last);
}
int main() {
  run(300, false);
  run(165, false, true);
  run(450, true);
  flow.report();
}
