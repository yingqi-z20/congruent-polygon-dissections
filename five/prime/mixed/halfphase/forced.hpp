#pragma once
#include "orbit.hpp"
namespace Orbit {
struct Forced {
  vector<Board> sy;
  Forced(int r) {
    for (int i = 1; i <= r; i++) {
      sy.emplace_back(i);
      sy.back().maxsteps = 200;
    }
  }
  // relative direction x in turns
  bool inX(const Angles &A, int sign, Band x, int extra = 0) {
    if (x.dhigh() > 5 * N / 32)
      return false;
    int m = x.dhigh();
    int zz = N - cosine[m] + (4 * N + 999) / 1000 + extra;
    // replace theta with pi/2 + signed t, allow gamma window
    Band base = (x * sign).right(Q);
    base.r += (13 * N + 6399) / 6400;
    for (auto &b : sy) {
      if (!b.run([&](int u) {
            auto [i, j] = b.xy[u / 2];
            Band k = (base + A.a * i - A.b * j) * 2 + A.z * (u % 2 ? 1 : -1);
            int w = abs(((k.x + N) & (2 * N - 1)) - N);
            return cosine[min(H, (w + k.r + 1) / 2)] <= zz;
          }))
        return true;
    }
    return false;
  }
  bool excludes(const Angles &A, int s, int scale) {
    Band a = A.a, b = A.b, z = A.z;
    auto f = [&](Band t) { return inX(A, s, t); };
    for (int i = 0; i <= 2 * scale; i++) {
      Band t{(i % 2 ? 1 : -1) * (i + 1) / 2 * (N / (8 * scale)), 0};
      if (!f(t))
        continue;
      // X with orientation u, W angle relative to T
      if (f(t + a + b) || f(t - a - b))
        return true;
      if (f(z * (-1) - t - a) || f(z * (-1) - t + b))
        return true;
      if ((f(t + a) && f(t - a - b * 2)) || (f(t - b) && f(t + b + a * 2)))
        return true;
      // Another vertex of a forced triple, represented by t
      if ((f(t - a) && f(t - a * 2 - b * 2)) ||
          (f(t + b) && f(t + b * 2 + a * 2)))
        return true;
      if ((f(t + a + b * 2) && f(t + a * 2 + b * 2)) ||
          (f(t - b - a * 2) && f(t - b * 2 - a * 2)))
        return true;
    }
    return false;
  }
};
} // namespace Orbit
