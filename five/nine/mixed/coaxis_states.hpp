#pragma once
#include "../direct/balls.hpp"
#include <algorithm>
#include <array>
#include <cmath>
#include <complex>
#include <cstdio>
#include <ctime>
#include <vector>
using namespace std;
using namespace nine;
enum { OW1 = 1, OW2, OS, OH, OT, OIv };
struct States {
  // For a pair z,Sz, type = D, F,G,I,J, where I = T F, J = S I
  // empty, f+, f with i, g+, g with j, f&g, then 4 D-types
  static constexpr int all = 1023, freeD = 63, allD = 960;
  struct State {
    int d, f, g, x, y;
  };
  const State p[10] = {{0, 0, 0, 0, 0}, {0, 1, 0, 0, 0}, {0, 1, 0, 1, 0},
                       {0, 0, 1, 0, 0}, {0, 0, 1, 0, 1}, {0, 1, 1, 0, 0},
                       {1, 0, 0, 0, 0}, {1, 0, 0, 1, 0}, {1, 0, 0, 0, 1},
                       {1, 0, 0, 1, 1}};
  int F = 0, G = 0, I0 = 0, J = 0, hn[1024] = {}, groups[1024] = {};
  int rot[4][4][16][16] = {};
  int moves[5][1024] = {};
  States() {
    for (int u = 0; u < 10; u++) {
      auto a = p[u];
      if (a.f)
        F |= 1 << u;
      if (a.g)
        G |= 1 << u;
      if (a.x)
        I0 |= 1 << u;
      if (a.y)
        J |= 1 << u;
      for (int v = 0; v < 10; v++) {
        auto b = p[v];
        if (a.x + b.x + b.g == a.d + a.f && a.y + b.y + b.f == a.d + a.g &&
            a.x + b.x + a.g == b.d + b.f && a.y + b.y + a.f == b.d + b.g)
          hn[1 << u] |= 1 << v;
      }
      if (!a.d)
        groups[1 << u] = 1 << (2 * a.f + a.g);
    }
    for (int j = 0; j <= all; j++) {
      int a = j & -j;
      hn[j] = hn[a] | hn[j ^ a];
      groups[j] = groups[a] | groups[j ^ a];
      moves[0][j] = hn[j];
      for (int k = 1; k <= 4; k++) {
        int s = k >= 3 ? F : I0,
            t = k >= 3 ? (k == 3 ? I0 : J) : (k == 1 ? F : G);
        moves[k][j] = (j & s ? t : 0) | (j & ~s ? all ^ t : 0);
      }
    }
    for (int m0 = 1; m0 < 4; m0++)
      for (int m1 = 1; m1 < 4; m1++)
        for (int a = 0; a < 16; a++)
          for (int b = 0; b < 16; b++) {
            int v = 0;
            for (int m = 0; m < 6; m++)
              for (int i = 0; i < 4; i++)
                if (a >> i & 1)
                  for (int j = 0; j < 4; j++)
                    if (b >> j & 1) {
                      int x = p[m].f + (i >> 1) + (j >> 1),
                          y = p[m].g + (i & 1) + (j & 1);
                      if (x <= 1 && y <= 1 && (m0 >> x & 1) && (m1 >> y & 1))
                        v |= 1 << m;
                    }
            rot[m0][m1][a][b] = v;
          }
  }
  int wmask(int g, int k, int a, int b) const {
    return rot[g][k][groups[a]][groups[b]] |
           ((g & 2) && (k & 2) && (a & allD) && (b & allD) ? allD : 0);
  }
  struct Site {
    int m[3];
  };
  Site reduce(int g, int k, Site s) const {
    return {{s.m[0] & wmask(g, k, s.m[1], s.m[2]),
             s.m[1] & wmask(g, k, s.m[0], s.m[2]),
             s.m[2] & wmask(g, k, s.m[0], s.m[1])}};
  }
};
using V = complex<double>;
struct Params {
  int alpha;
  double c, a, b, x, y;
};
struct Proposal : States {
  // Physical frame, S conjugation. Work with a 120-degree sector.
  int n = 0, N = 0, total = 0;
  struct Grid {
    int p, q;
    int next[15];
  };
  vector<Grid> grid;
  vector<V> pos;
  vector<vector<Site>> hist;
  V u, t;
  Params a;
  V w = polar(1., 2 * acos(-1.) / 3), rot[3] = {1., w, conj(w)};
  V T(V z) const { return t + u * (a.alpha ? conj(z) : z); }
  V Tinv(V z) const {
    V v = conj(u) * (z - t);
    return a.alpha ? conj(v) : v;
  }
  V move(V z, int j) const {
    if (!j)
      return a.c - z;
    if (!(j & 1))
      z = conj(z);
    return j <= 2 ? T(z) : Tinv(z);
  }
  int gates(V z, double margin) const {
    double pp = -10;
    for (int j = 0; j < 9; j++)
      pp = max(pp, real(z * plane[j]));
    return pp > h + margin ? 1 : pp < h - margin ? 2 : 3;
  }
  V plane[9];
  double h = cos(acos(-1.) / 9);
  vector<int> table;
  int cs;
  void setmesh(int den) {
    if (n == den)
      return;
    n = den;
    cs = 3 * n + 4;
    int K = cs * 2 + 1;
    table.assign(K * K, -1);
    pos.clear();
    int r = n + (n + 2) / 3 + 1;

    for (int x = 0; x <= r * 2; x++)
      for (int y = 0; y <= r * 2; y++) {
        if ((x == 0 || y > 0) && x * x - x * y + y * y <= r * r) {
          // points x + y w. Rotation makes coordinates -y, x-y
          int a = x, b = y;
          for (int j = 0; j < 3; j++) {
            table[(a + cs) * K + (b + cs)] = int(pos.size() * 3) + j;
            int k = a;
            a = -b;
            b = k - b;
          }
          pos.push_back((double(x) + double(y) * w) / double(n));
        }
      }
    total = pos.size();
    N = K;
    grid.resize(total + 1);
  }
  int find(V z) const {
    double b = imag(z) * n / imag(w), a = real(z) * n + b * .5;
    int u = int(round(a)) + cs, v = int(round(b)) + cs;
    if (u < 0 || u >= N || v < 0 || v >= N)
      return total * 3;
    int p = table[u * N + v];
    return p < 0 ? total * 3 : p;
  }
  void setup(Params p, double margin) {
    a = p;
    u = polar(1., a.b * acos(-1.) / 180);
    t = V(a.x, a.y);
    for (int j = 0; j < 9; j++)
      plane[j] = -polar(1., (j * 40 - a.a) * acos(-1) / 180.);
    for (int i = 0; i < total; i++) {
      auto &e = grid[i];
      V z = pos[i];
      e.p = gates(z, margin);
      e.q = gates(conj(z), margin);
      for (int j = 0; j < 15; j++)
        e.next[j] = find(move(z * rot[j / 5], j % 5));
    }
    auto &e = grid[total];
    e.p = e.q = 1;
    for (auto &j : e.next)
      j = total * 3;
  }
  Site collect(int i, int depth) const {
    auto &e = grid[i];
    Site v = {{all, all, all}};
    if (depth)
      for (int j = 0; j < 15; j++) {
        int k = e.next[j];
        v.m[j / 5] &= moves[j % 5][hist[depth - 1][k / 3].m[k % 3]];
      }
    return v;
  }
};
struct TreeSolver : Proposal {
  struct Rec {
    int b, g, k;
  };
  using Tree = vector<Rec>;
  struct Cert {
    Tree tree;
    D root;
  };
  // For the proposal mesh, current actual point belongs to the frame
  // with grid index i, rotated by w^shift. Attach the smaller tree
  // establishing the constraint on the port containing the actual point.
  bool pull(int i, int shift, int d, int port, int allow, Tree &t) {
    if (int(t.size()) > 450)
      return false;
    auto &e = grid[i];
    Site msg = collect(i, d);
    int g = e.p, h = e.q;
    auto restricts = [&](int g, int h, Site s) {
      int z = reduce(g, h, s).m[shift];
      return port < 0 ? !z : !(moves[port][z] & ~allow);
    };
    if (!restricts(g, h, msg))
      return false;
    int active = 0;
    for (int k = 0; k < 15; k++) {
      if (!d)
        break;
      int j = e.next[k];
      int b = hist[d - 1][j / 3].m[j % 3];
      if (moves[k % 5][b] != all)
        active |= 1 << k;
    }
    for (int k = 14; k >= 0; k--)
      if (active >> k & 1) {
        int x = k / 5;
        Site s = msg;
        s.m[x] = all;
        for (int j = x * 5; j < x * 5 + 5; j++)
          if (j != k && (active >> j & 1)) {
            int v = e.next[j];
            s.m[x] &= moves[j % 5][hist[d - 1][v / 3].m[v % 3]];
          }
        if (restricts(g, h, s)) {
          msg = s;
          active ^= 1 << k;
        }
      }
    if (restricts(3, h, msg))
      g = 3;
    if (restricts(g, 3, msg))
      h = 3;
    int mask = 0;
    for (int k = 14; k >= 0; k--) {
      int j = (k + 5 * shift) % 15;
      if (active >> j & 1) {
        mask |= 1 << k;
        int v = e.next[j], l = k % 5;
        if (!pull(v / 3, v % 3, d - 1, l, moves[l][hist[d - 1][v / 3].m[v % 3]],
                  t))
          return false;
      }
    }
    t.push_back({mask, g, h});
    return true;
  }
  template <class F0> bool propose(int maxd, F0 checkit, int maxcert = 24) {
    hist.resize(maxd + 1);
    for (int d = 0; d <= maxd; d++) {
      auto &v = hist[d];
      v.resize(total + 1);
      bool changed = false;
      int tries = 0;
      for (int i = 0; i <= total; i++) {
        auto &p = grid[i];
        v[i] = reduce(p.p, p.q, collect(i, d));
        if (!v[i].m[0]) {
          if (i == total || ++tries > maxcert)
            return false;
          Cert C;
          C.root = {I(round(pos[i].real() * H)), I(round(pos[i].imag() * H)),
                    0};
          if (pull(i, 0, d, -1, 0, C.tree) && checkit(C))
            return true;
        }
        if (!d || v[i].m[0] != hist[d - 1][i].m[0] ||
            v[i].m[1] != hist[d - 1][i].m[1] ||
            v[i].m[2] != hist[d - 1][i].m[2])
          changed = true;
      }
      if (!changed || tries)
        return false;
    }
    return false;
  }
  struct Box {
    I c, x, y, a, b, dc, dx, dy, da, db;
  };
  Polygon poly;
  D angle, off, step, sh, w1 = unit(3 * H), w2 = w1.conj();
  int alpha;
  void prepare(Box g0, int inv) {
    alpha = inv;
    angle = unit(-g0.a, g0.da);
    step = unit(g0.b, g0.db);
    off = {g0.x, g0.y, g0.dx + g0.dy};
    sh = {g0.c, 0, g0.dc};
  }
  D advance(D z, int port) const {
    if (!port)
      return sh - z;
    if (!(port & 1))
      z = z.conj();
    if (port <= 2)
      return off + (alpha ? z.conj() : z).rot(step);
    z = (z - off).rot(step.conj());
    return alpha ? z.conj() : z;
  }
};
