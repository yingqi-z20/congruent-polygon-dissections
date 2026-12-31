// This numerical search proposes windows. check_windows.py verifies every one.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <stdexcept>

namespace {
constexpr int steps = 192;
using Q = std::array<double, 4>;
struct Box {
  Q a, b; // arguments at point, and an upper bound for their variation
};
double distance(double x) {
  double y = std::abs(std::remainder(x, 2.0));
  return std::min(std::abs(y - 2.0 / 3), 1 - y);
}
int sign(Box z) {
  double v = 1, err = 0;
  for (int i = 0; i < 4; ++i) {
    v += (i == 3 ? -2 : 2) * std::cos(std::acos(-1.) * z.a[i]);
    err += 6.32 * z.b[i];
  }
  return v > err + .0001 ? 1 : (v < -err - .0001 ? -1 : 0);
}
bool safe(Box b, Box c) {
  for (int i = 0; i < 3; ++i) {
    if (distance((b.a[i] + c.a[i]) / 2) <=
        std::abs(b.a[i] - c.a[i]) / 2 + std::max(b.b[i], c.b[i]) + 1e-9)
      return false;
  }
  return true;
}
template <class Func>
bool search(int left, int right, Func f, char label, int i, int j, int m,
            int len = 1000000) {
  int last = left, prev = 0;
  Box box{};
  for (int x = left; x <= right; x++) {
    Box t = f(x / double(steps));
    int s = sign(t);
    if (!s)
      continue;
    if (s == -prev && x - last <= len && safe(box, t)) {
      std::printf("%c %d %d %d %d %d\n", label, i, j, m, last, x);
      return true;
    }
    last = x;
    box = t;
    prev = s;
  }
  return false;
}
void cover(int i, int j, int d) {
  if (std::abs(i - j) > d / 2 + 2)
    return;
  if (64 * (std::max(i, j) + 1) <= d ||
      150 * (std::max(std::abs(i - d / 2), std::abs(j - d)) + 1) <= d)
    return;
  if (search(
          0, steps * std::min(350, d / 2),
          [&](double x) {
            double e = x / d;
            return Box{{x, (i - d / 2) * e, (i + d / 2) * e, j * e},
                       {0, e, e, e}};
          },
          'C', i, j, d))
    return;
  if (d >= 16384)
    throw std::runtime_error("central");
  for (int a : {-1, 1})
    for (int b : {-1, 1})
      cover(2 * i + a, 2 * j + b, 2 * d);
}
void corner(int i, int j) {
  for (int m = 1; m <= 192; m++) {
    double s = m / 24.;
    if (search(
            -2 * steps, 2 * steps,
            [&](double t) {
              double q = 1.0 / 50;
              double ep = (abs(i) < 1024 ? s / 1024 : 0) + q;
              double eq = (abs(j) < 1024 ? s / 1024 : 0) + q;
              double u = s * i / 1024, v = s * j / 1024;
              return Box{{t, u, t + u, t + v}, {0, ep, ep, eq}};
            },
            'B', i, j, m))
      return;
  }
  std::fprintf(stderr, "corner %d %d\n", i, j);
  throw std::runtime_error("corner");
}
void tail(int i) {
  for (int k = 1; k <= 96; k++) {
    double t = k / 48., a = i / 256., e = 1. / 32., q = (t + e) / 256;
    if (search(
            -steps, 2 * steps,
            [&](double y) {
              return Box{{t, y + a * t, y + (a + 1) * t, y},
                         {e, q - a * e, q + (a + 1) * e, 0}};
            },
            'T', i, 0, k, steps))
      return;
  }
  std::fprintf(stderr, "tail %d\n", i);
  throw std::runtime_error("tail");
}
} // namespace
int main() {
  for (int i = -255; i < 0; i += 2)
    tail(i);
  for (int i = -1023; i < 1024; i += 2) {
    corner(i, 1024);
    corner(1024, i);
  }
  for (int i = 1; i < 97 * 16; i += 2)
    for (int j = 1; j < 96 * 16; j += 2)
      cover(i, j, 32);
}
