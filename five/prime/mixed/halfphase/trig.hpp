// Fixed point trigonometry from ../finite.cpp. See ../有限角权重.md.
#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
using namespace std;

namespace fixed {
using I = int64_t;
using Z = __int128_t;
constexpr I F = I(1) << 48, P = 884279719003555LL, S = I(1) << 20,
            D = 100000000;
constexpr int N = 48;
void check(bool ok) {
  if (!ok)
    throw runtime_error("invalid finite-angle record");
}
I mul(I a, I b) { return I(Z(a) * b / F); }
I ceilDiv(Z a, I b) {
  check(a >= 0 && b > 0 && a < Z(1LL << 61) * b);
  return I((a + b - 1) / b);
}
I up(I a, I b) { return ceilDiv(Z(a) * b, F); }
I square(I a) { return up(a, a); }
// Angles measured in turns, with denominator F.
I cs(I angle) {
  I a = abs(angle % F);
  if (a > F / 2)
    a = F - a;
  bool neg = a > F / 4;
  if (neg)
    a = F / 2 - a;
  I r = mul(2 * P, a), z = mul(r, r), s = F, x = F;
  for (int i = 1; i <= 15; i++) {
    x = -mul(x, z) / ((2 * i - 1) * 2 * i);
    s += x;
  }
  return (neg ? -1 : 1) * clamp<I>(s, 0, F);
}
I sn(I a) { return cs(F / 4 - a); }
I negExp(I a) {
  check(0 <= a && a <= 48 * F);
  I x = a / 128, s = F, q = F;
  for (int j = 1; j <= 16; j++) {
    q = -mul(q, x) / j;
    s += q;
  }
  s = clamp<I>(s, 0, F);
  for (int j = 0; j < 7; j++)
    s = mul(s, s);
  return s;
}
I posUp(I x) {
  check(0 <= x && x <= 2 * F);
  I v = negExp(x) - 10000;
  return ceilDiv(Z(F) * F, v);
}
} // namespace fixed
