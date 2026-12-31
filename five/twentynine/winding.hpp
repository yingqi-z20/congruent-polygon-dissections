// Inside Cover. See ../prime/mixed/端点绕数.md.
// At one X endpoint, both kinds of column have a gap of d-1 labels.
// A simple nonzero circuit must have at least gcd(A,B) net crossings.
bool endpointWinding(bool radius = false) const {
  if (M.d < 12 || h.G > N / 2)
    return false;
  Arc a = V.bounds(1, 0), b = V.bounds(0, 1);
  int A = (a.mid() + D2) / F, B = (b.mid() + D2) / F;
  if (A < 1 || B < A || A + B >= 29 ||
      max({A * F - a.l, a.r - A * F, B * F - b.l, b.r - B * F}) > F / 32)
    return false;
#ifdef CYCLE_RATIO
  // A strictly shorter interval for the negative columns. Test the
  // whole cone of edge counts, not only its zero-winding members.
  bool pos = false, neg = false;
  for (int m = 0; m <= 29; ++m)
    for (int n = 0; n <= 29 - m; ++n) {
      int step = m * A - n * B;
      if ((!m && !n) || step % 29 || step / 29 > max(0, A - M.d + 1) ||
          -step / 29 > max(0, B - M.d + int(radius)))
        continue;
      Ray delta{m, -n, -step};
      bool plus = V.positive(delta), minus = V.positive(-delta);
      pos |= plus;
      neg |= minus;
      if (pos && neg)
        return false;
      if (!plus && !minus && m && n && (m - n) % (6 * gcd(m, n)) == 0)
        return false;
    }
  return true;
#else
  (void)radius;
  int g = gcd(A, B);
  if (B - M.d + 1 >= g)
    return false;
  Arc r = V.bounds(B, -A);
  return (B - A) % (6 * g) || gcd(A / g, 6) != 1 || gcd(B / g, 6) != 1 ||
         r.l > 0 || r.r < 0 || A == B;
#endif
}
#ifdef OUTER_WINDING
// A vertex of X need not have a small translation. If its preimage is
// far enough from the origin, the Y copies give a shifted no-carry grid.
bool outerWinding(Poly &p) const {
  if (!endpointWinding(true))
    return true;
  // |p_g-v| <= (H+c)/C_(1/4) <= H+1/2000 + (1001/1000)c
  // for the endpoint opposite the sign of y. Project to (g+sgn g)/2.
  I C = co((M.d + 1) * D2), S = sn((M.d + 1) * D2);
  for (int sign : {-1, 1})
    if (!p.clip({-(1001 * U / 1000 + 1), -C, sign * S, U / 2000 + 24}))
      return false;
  return true;
}
#endif
