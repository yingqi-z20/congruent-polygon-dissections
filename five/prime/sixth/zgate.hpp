#pragma once
#include "check.hpp"
struct Dir {
  I x = 0, y = 0;
  explicit Dir(I theta) : x(cosine(theta)), y(cosine(theta - 3 * H / 2)) {}
  Dir() = default;
  Dir(I a, I b) : x(a), y(b) {}
  Dir operator-(Dir p) const { return {x - p.x, y - p.y}; }
};
struct Gate {
  static constexpr int N = 24;
  vector<Dir> normals;
  vector<int> order;
  Dir fix[6];
  Gate() {
    for (int k = 0; k < 2 * N; k++)
      normals.emplace_back(k * 3 * H / N);
    for (int i = 0; i < 6; i++)
      fix[i] = Dir(i * H);
    for (int j : {0, N, N / 2, 3 * N / 4, N / 4})
      order.push_back(j);
    for (int j = 0; j < N; j++)
      if (j % (N / 4))
        order.push_back(j);
  }
  struct Shift {
    I x = 0, y = 0, w = 0, h = 0, cost = 0;
    bool fails(const Dir &d) const {
      I g = d.x * x + d.y * y;
      return g + cost > abs(d.x) * w + abs(d.y) * h + 512 * H;
    }
  };
  bool excluded(const Box &b, bool disk) {
    int a[4] = {0, -1, 1, 3};
    I x[4] = {H + b.m[E], H, H, H + b.m[A]}, y[4] = {0, 0, 0, b.m[B]};
    I w[4] = {b.w[E], 0, 0, b.w[A]}, h[4] = {0, 0, 0, b.w[B]};
    I delta = (10472 * b.w[V] + 9999) / 10000;
    Shift s[4][5 + 36];
    Dir pos[3][6];
    bool seen[3][6] = {};
    auto rot = [&](int j, int i) {
      require(-1 <= i && i <= 2);
      j = (j + 30) % 6;
      if (!i)
        return fix[j];
      if (i < 0) {
        i = 1;
        j = (6 - j) % 6;
        return Dir(cosine(j * H + b.m[V]), -cosine(j * H + b.m[V] - 3 * H / 2));
      }
      if (!seen[i][j]) {
        pos[i][j] = Dir(j * H + i * b.m[V]);
        seen[i][j] = true;
      }
      return pos[i][j];
    };
    bool ready[4] = {};
    auto prepare = [&](int i, int lo, int hi) {
      int iz = i == 3;
      for (int j = lo; j < hi; j++)
        if (i != j) {
          int iq = a[i], q = iz;
          Dir r, c;
          I dx = 0, dy = 0;
          if (j < 5) {
            iq -= j < 4 ? a[j] : -3;
            q -= j == 3 ? 1 : j == 4 ? -1 : 0;
            r = rot(iq, q);
            if (!j)
              c = r;
            if (j >= 3) {
              dx = b.m[A];
              dy = (j == 3 ? 1 : -1) * b.m[B];
            }
          } else {
            int m = (j - 5) % 18, k = m % 3, f = m / 3, sgn = j < 23 ? 1 : -1;
            iq -= f;
            r = rot(iq, q);
            c = rot(a[i] + sgn, q) - rot(iq + 2 * k, q);
          }
          I px = r.x * (H + dx) - r.y * dy + c.x * b.m[E];
          I py = r.y * (H + dx) + r.x * dy + c.y * b.m[E];
          I extra = 256 * H;
          I rx = abs(c.x) * b.w[E] + U * w[i] + extra;
          I ry = abs(c.y) * b.w[E] + U * h[i] + extra;
          if (j == 3 || j == 4) {
            rx += abs(r.x) * b.w[A] + abs(r.y) * b.w[B];
            ry += abs(r.y) * b.w[A] + abs(r.x) * b.w[B];
          }
          if (q) {
            I change = I(Z(abs(q)) *
                         (abs(px) + abs(py) + rx + ry - U * (w[i] + h[i])) *
                         delta / H) +
                       1;
            rx += change;
            ry += change;
          }
          auto &z = s[i][j];
          z.x = px / U - x[i];
          z.y = py / U - y[i];
          z.w = rx / U + 3;
          z.h = ry / U + 3;
          if (!disk)
            z.cost = Cert::phaseValue(
                b.low(L),
                Cert::phaseRange(iq * H + q * b.m[F], abs(q) * b.w[F]).first);
          else {
            I l = max<I>(0, abs(z.x) - z.w), m = max<I>(0, abs(z.y) - z.h);
            z.cost = I(Z(b.low(L)) * U * (l * l + m * m) / (2 * Z(H) * H));
          }
        }
    };
    for (int i = 0; i < 4; i++)
      prepare(i, 0, 5);
    auto ok = [&](int k) {
      for (int r = 0; r < 2; r++) {
        auto &d = normals[r ? (2 * N - k) % (2 * N) : k];
        for (int i = 0; i < 4; i++) {
          auto possible = [&](int m, int n) {
            for (int j = m; j < n; j++)
              if (i != j && s[i][j].fails(d))
                return false;
            return true;
          };
          if (!possible(0, 4))
            continue;
          if (!s[i][4].fails(d))
            return true;
          if (!ready[i]) {
            prepare(i, 5, 41);
            ready[i] = true;
          }
          if (possible(5, 23) || possible(23, 41))
            return true;
        }
      }
      return false;
    };
    for (int j = 0; j <= N; j++)
      if (!ok(order[j])) {
        if (j)
          swap(order[j], order[0]);
        return true;
      }
    return false;
  }
};
