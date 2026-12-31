#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cmath>
#include <complex>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <tuple>
#include <vector>
using namespace std;
using C = complex<double>;
constexpr double pi = 3.141592653589793238, deg = pi / 180, inf = 1e20;
C rot(double a) { return polar(1., a * deg); }
double dot(C a, C b) { return real(conj(a) * b); }
double cap(double a) {
  a -= floor(a);
  return 4 * a * (1 - a);
}
using Mask = array<unsigned char, 15>;
Mask all{3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 63, 63, 63};
struct Rules {
  int Q[6][4] = {}, Y[3][4] = {}, T[3][64] = {}, sub[3][6] = {};
  int count = 0, full = 0, edges;
  Rules(int beta) : edges((beta < 0) ? 12 : 15) {
    int states[4][4] = {
        {1, 0, 0, 2}, {0, 16, 0, 0}, {0, 0, 32, 0}, {4, 0, 0, 8}};
    for (int i = -1; i < 3; i++)
      for (int j = -1; j < 3; j++)
        for (int bb = 0; bb < 8; bb++) {
          if ((i < 0) != (j < 0))
            continue;
          int tc[3] = {};
          bool ok = true;
          if (beta < 0) {
            if (bb != (i < 0 ? 0 : 7))
              continue;
          } else
            for (int k = 0; k < 3; k++) {
              int target = (bb >> k) & 1;
              int a = target - int(i >= 0 && i != k),
                  b = target - int(j >= 0 && j != k);
              if (a < 0 || b < 0) {
                ok = false;
                break;
              }
              tc[k] = states[(i == k) + 2 * (j == k)][a + 2 * b];
              assert(tc[k]);
            }
          if (!ok)
            continue;
          int bit = 1 << count++;
          for (int k = 0; k < 3; k++) {
            for (int u = 0; u < 4; u++) {
              if (u & (1 << (i == k)))
                Q[k][u] |= bit;
              if (u & (1 << (j == k)))
                Q[k + 3][u] |= bit;
              if (u & (1 << ((bb >> k) & 1)))
                Y[k][u] |= bit;
            }
            if (beta >= 0)
              for (int u = 0; u < 64; u++)
                if (u & tc[k])
                  T[k][u] |= bit;
          }
        }
    assert(count == (beta < 0 ? 10 : 20));
    full = (1 << count) - 1;
    if (beta >= 0)
      for (int k = 0; k < 3; k++)
        for (int m = 0; m < 6; m++) {
          int bit = 1 << m,
              corr = (bit & 9) | ((bit & 2) << 1) | ((bit & 4) >> 1) |
                     (beta == 2 ? ((bit & 48) ? 48 : 0)
                      : beta    ? ((bit & 16) << 1) | ((bit & 32) >> 1)
                                : (bit & 48));
          sub[k][m] = T[k][corr];
        }
  }
  bool update(const Mask &a, int p[3], Mask &out) const {
    int z = full;
    for (int j = 0; j < 6; j++)
      z &= Q[j][a[j]];
    for (int k = 0; k < 3; k++) {
      int x = a[6 + k], y = a[9 + k], s = p[k];
      bool zero = x & y & 1, one = ((x & 1) && (y & 2)) || ((x & 2) && (y & 1));
      int m = ((s != 1 && zero) || (s != 0 && one)) + 2 * (s != 0 && zero);
      z &= Y[k][m];
      if (edges == 15)
        z &= T[k][a[12 + k]];
    }
    if (!z)
      return false;
    for (int k = 0; k < 6; k++)
      out[k] = int(bool(z & Q[k][1])) + 2 * int(bool(z & Q[k][2]));
    for (int k = 0; k < 3; k++) {
      int s = p[k];
      for (int j = 0; j < 2; j++) {
        int u = 6 + j * 3 + k, y = a[6 + (j ^ 1) * 3 + k];
        bool zero =
            ((z & Y[k][2]) && s != 0 && (y & 1)) ||
            ((z & Y[k][1]) && ((s != 0 && (y & 2)) || (s != 1 && (y & 1))));
        bool one = (z & Y[k][1]) && s != 0 && (y & 1);
        out[u] = a[u] & (zero + 2 * int(one));
      }
      if (edges == 15) {
        int v = 0;
        for (int m = 0; m < 6; m++)
          v |= int(bool(z & sub[k][m])) << m;
        out[12 + k] = v;
      } else
        out[12 + k] = 63;
    }
    return true;
  }
};

#include <cstdint>
using Word = uint64_t;
int rev(int j) { return j < 12 ? (j + 6) % 12 : j; }
struct Observation {
  Word code;
  int k, val;
};
using Tree = vector<Observation>;
constexpr int Dmax = 14;
struct Point {
  double x;
  Mask m;
};
using Fn = vector<Point>;
struct Event {
  double x;
  int e, v;
  bool operator<(Event b) const { return x < b.x; }
};
struct Node {
  int id[15];
  C step[15];
  double limit[3];
  array<Fn, Dmax + 1> f;
};
struct Test : Rules {
  int range;
  vector<Node> nodes;
  vector<Event> ev;
  double eps = 1e-6;
  Test(int b, int rr = 4) : Rules(b), range(rr), nodes(2 * (2 * rr + 1)) {}
  void setup(int rr, double c, double e, C d, double V, double angle, double L,
             double psi, double phase, double tol) {
    eps = tol;
    range = rr;
    assert(2 * (2 * rr + 1) <= int(nodes.size()));
    for (int i = -range; i <= range; ++i)
      for (int j = 0; j < 2; j++) {
        int ix = 2 * (i + range) + j;
        auto &a = nodes[ix];
        auto tr = rot(-angle - V * i) * double(j ? -1 : 1);
        for (int k = 0; k < 3; k++) {
          C h = conj(rot(k * 120)) * tr;
          double ph = phase + i * psi + j * .5 + k / 3.;
          a.limit[k] = -c * h.real() - L * cap(ph);
          for (int dir = 0; dir < 2; dir++) {
            C u = rot(dir ? V : -V), t = dir ? conj(d) : d;
            int pos = k + 3 * dir;
            a.id[pos] = ix + (dir ? -2 : 2);
            a.step[pos] = h * u * t;
            a.id[6 + pos] = ix + (dir ? 2 : -2);
            a.step[6 + pos] = -h * t;
          }
          a.id[12 + k] = ix ^ 1;
          a.step[12 + k] = -e * h;
        }
      }
  }
  bool ok(int ix) const { return ix >= 0 && ix < 2 * (2 * range + 1); }
  int collect(int ix, int d, int edge, double x) const {
    if (!d || !ok(ix))
      return all[edge];
    auto &f = nodes[ix].f[d];
    int l = 0, r = int(f.size());
    while (l + 1 < r) {
      int k = (l + r) / 2;
      if (f[k].x <= x)
        l = k;
      else
        r = k;
    }
    return f[l].m[edge];
  }
  int proj(Mask &m, int p[], int edge) const {
    Mask r;
    if (!update(m, p, r))
      return 0;
    return edge < 0 ? 1 : r[edge];
  }
  int traceCount;
  bool trace(int ix, int d, double x, int want, int target, Word code,
             Tree &t) {
    if (++traceCount > 350 || d <= 0 || !ok(ix))
      return false;
    auto &a = nodes[ix];
    int p[3];
    for (int k = 0; k < 3; k++)
      p[k] = x < a.limit[k] - eps ? 1 : x > a.limit[k] + eps ? 0 : 2;
    Mask m = all;
    for (int e = 0; e < edges; e++)
      m[e] = collect(a.id[e], d - 1, rev(e), x + a.step[e].real());
    auto good = [&]() { return !(proj(m, p, want) & ~target); };
    if (!good())
      return false;
    for (int e = edges - 1; e >= 0; e--) {
      if (m[e] != all[e]) {
        int prev = m[e];
        m[e] = all[e];
        if (!good())
          m[e] = prev;
      }
    }
    for (int k = 0; k < 3; k++)
      if (p[k] != 2) {
        int prev = p[k];
        p[k] = 2;
        if (!good()) {
          p[k] = prev;
          t.push_back({code, k, prev});
        }
      }
    for (int e = 0; e < edges; e++)
      if (m[e] != all[e]) {
        if (e >= 12)
          for (int bit = 1; bit <= 32; bit *= 2)
            if (!(m[e] & bit)) {
              m[e] |= bit;
              if (!good())
                m[e] ^= bit;
            }
        if (!trace(a.id[e], d - 1, x + a.step[e].real(), rev(e), m[e],
                   code * 16 + (e + 1), t))
          return false;
      }
    return true;
  }
  int revise(int ix, int depth, Tree &t, double &x) {
    Node &a = nodes[ix];
    auto &g = a.f[depth];
    g.clear();
    ev.clear();
    int p[3] = {1, 1, 1};
    for (int k = 0; k < 3; k++) {
      ev.push_back({a.limit[k] - eps, k + 15, 2});
      ev.push_back({a.limit[k] + eps, k + 15, 0});
    }
    Mask in = all;
    if (depth > 1)
      for (int e = 0; e < edges; e++) {
        int k = a.id[e];
        if (!ok(k))
          continue;
        auto &f = nodes[k].f[depth - 1];
        int j = rev(e);
        int last = in[e] = f[0].m[j];
        for (int z = 1; z < (int)f.size(); z++) {
          int u = f[z].m[j];
          if (u != last)
            ev.push_back({f[z].x - a.step[e].real(), e, u});
          last = u;
        }
      }
    sort(ev.begin(), ev.end());
    ev.push_back({inf, 0, 0});
    double prev = -inf;
    Mask last{};
    double gap = 0;
    for (auto &b : ev) {
      if (b.x > prev + 1.e-9) {
        Mask cur;
        if (!update(in, p, cur)) {
          if (gap < b.x - prev) {
            gap = b.x - prev;
            x = (b.x + prev) * .5;
          }
        } else if (cur != last) {
          g.push_back({prev, cur});
          last = cur;
        }
      }
      if (b.e < 15)
        in[b.e] = b.v;
      else
        p[b.e - 15] = b.v;
      prev = b.x;
    }
    if (gap) {
      t.clear();
      traceCount = 0;
      return trace(ix, depth, x, -1, 0, 0, t) ? 1 : -1;
    }
    return g.size() > 800 ? -1 : 0;
  }
  int find(int d, Tree &t, double &x) {
    for (int dep = 1; dep <= d; dep++)
      for (int q = 0; q < 2 * range + 1; q++)
        for (int j = 0; j < 2; j++) {
          int ix = 2 * (range + (q % 2 ? -(q + 1) / 2 : q / 2)) + j;
          int val = revise(ix, dep, t, x);
          if (val)
            return val > 0 ? ix : -1;
        }
    return -1;
  }
};
