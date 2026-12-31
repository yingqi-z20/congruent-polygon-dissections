// Included inside Cover.  The two reflected images of W forbid interior
// points of X on four rays from v.  Certify a gap in the other four pieces
// by eliminating a strictly positive distance along any one ray.
struct RayFace {
  Cut b;
  I w;
};
struct ForbiddenLine {
  Arc lambda;
  array<RayFace, 29> faces;
};
array<ForbiddenLine, 4> lineData;
bool preparedLines = false;

void prepareLines() {
  ck(!DIRECT && !h.radial && M.forms.size() == 1);
  int k = 0;
  for (Arc a : {V.bounds(-1, 0), V.bounds(0, 1)}) {
    Arc half{divfloor(a.l, 2), -divfloor(-a.r, 2)};
    for (I rev : {0LL, N / 2}) {
      auto &s = lineData[k++];
      s.lambda = half - h.t + rev;
      for (int i = 0; i < 29; i++) {
        I n = h.w0 + i * F;
        // L(b)+w*rho < 0 suffices for the polygon inequality.
        s.faces[i] = {{0, co(n), sn(n), H() - 16},
                      -Circle::low(s.lambda + (N / 2 - n))};
      }
    }
  }
  preparedLines = true;
}

// If the lower bound from a and the upper bound from b conflict,
// (-b.w * L(a) + a.w * L(b)) / U <= 0. Round outwards.
static Cut stalled(RayFace a, RayFace b) {
  ck(a.w < 0 && b.w > 0);
  auto x = [&](I l, I r) { return (a.w * r - b.w * l) / U; };
  auto p = a.b, q = b.b;
  return {x(p.x, q.x), x(p.y, q.y), x(p.z, q.z), x(p.v, q.v) + 9};
}

bool lineGap(Why &best) {
  if (M.forms.size() != 1 || h.radial || DIRECT)
    return false;
  if (!preparedLines)
    prepareLines();
  const auto &p = *h.dom;
  auto &c = *h.ctr;
  const I f = Circle::slope(M.e, h.G);
  bool found = false;
  Why e;
  auto candidateCut = [&](Cut k) {
    if (c.eval(k) <= SLACK * W)
      return false;
    if (p.range(k).first <= 0)
      e.v.push_back(k);
    return true;
  };
  auto tryRay = [&](const ForbiddenLine &s) {
    e.v.clear();
    // This version requires the starting point v to be strictly inside.
    for (auto b : s.faces)
      if (!candidateCut(-b.b))
        return false;
    // Floating point here only selects two supporting directions.
    auto cos0 = [](I j) { return double(co(j)) / U; };
    auto sin0 = [](I j) { return double(sn(j)) / U; };
    const I m = s.lambda.mid(), l = ell * D2;
    double x = double(c.b) / W, y = double(c.c) / W, z = double(c.a) / W;
    double dx = cos0(m), dy = sin0(m);
    double b = x * dx + y * dy;
    double r = sqrt(max(0., 1. - x * x - y * y + b * b)) - b;
    double X0 = x + r * dx, Y0 = y + r * dy;
    auto aim = [&](double u, double v) {
      if (!isfinite(u) || !isfinite(v) || (!u && !v))
        return m;
      double a = atan2(v, u) * (double(N) / 6.283185307179586);
      return abs(a) < N ? I(a) : m;
    };
    I t = aim(X0 - z * cos0(l), Y0 + z * sin0(l));
    I u = aim(X0 - x * cos0(2 * l) + y * sin0(2 * l),
              Y0 + x * sin0(2 * l) + y * cos0(2 * l));
    RayFace outsideY{{co(t + l) - f, -co(t), -sn(t), -U - 24},
                     -Circle::low(s.lambda + (-t))};
    RayFace outsideSX{
        {-f, co(u + 2 * l) - co(u), -sn(u + 2 * l) - sn(u), -U - 32},
        -Circle::low(s.lambda + (-u))};
    if (outsideY.w >= 0 || outsideSX.w >= 0)
      return false;
    for (auto upper : s.faces)
      if (upper.w > 0 && (!candidateCut(stalled(outsideY, upper)) ||
                          !candidateCut(stalled(outsideSX, upper))))
        return false;
    return true;
  };
  for (const auto &s : lineData)
    if (tryRay(s)) {
      found = true;
      e.reduce(p);
      if (best.v.empty() || e.v.size() < best.v.size())
        best.v.swap(e.v);
      if (best.v.size() < 2)
        break;
    }
  return found;
}
