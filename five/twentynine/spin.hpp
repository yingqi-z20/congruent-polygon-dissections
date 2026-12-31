// Included after rays.hpp inside Cover. Two positive radii are identical.
// Their directions differ by a+b. If both points can only be covered by X,
// the interiors of the two orientation-preserving images overlap.
struct Spin {
  Arc ray[2];
  array<RayFace, 29> faces;
  bool ready = false;
};
array<Spin, 17> spinData;
int lastSpin = 0;
void resetSpin() {
  for (auto &s : spinData)
    s.ready = false;
  lastSpin = 0;
}
Spin &getSpin(int k) {
  ck(0 <= k && k < int(spinData.size()));
  auto &s = spinData[k];
  if (s.ready)
    return s;
  auto d = V.bounds(1, 1);
  if (d.mid() > N / 2)
    d = d + (-N);
  Arc theta{divfloor(d.l, 2), -divfloor(-d.r, 2)};
  I center = (k % 2 ? 1 : -1) * I((k + 1) / 2) * D2;
  s.ray[0] = theta + center;
  s.ray[1] = (-theta) + center;
  for (int i = 0; i < 29; i++) {
    I n = h.w0 + i * F;
    I w = -min(Circle::low(s.ray[0] + (N / 2 - n)),
               Circle::low(s.ray[1] + (N / 2 - n)));
    s.faces[i] = {{0, co(n), sn(n), H() - 16}, w};
  }
  s.ready = true;
  return s;
}

bool spinGap(Why &best) {
  if (M.forms.size() != 1 || h.radial || DIRECT)
    return false;
  auto &p = *h.dom;
  auto &c = *h.ctr;
  I f = Circle::slope(M.e, h.G), l = ell * D2;
  Why start;
  for (auto &b : getSpin(0).faces) {
    Cut a = -b.b;
    if (c.eval(a) <= SLACK * W)
      return false;
    if (p.range(a).first <= 0)
      start.v.push_back(a);
  }
  bool found = false;
  auto test = [&](Spin &s) {
    // Select supporting directions using the proposed point only.
    // All inequalities are then checked with integral outward bounds.
    double x = double(c.b) / W, y = double(c.c) / W, z = double(c.a) / W;
    auto C = [](I t) { return double(co(t)) / U; };
    auto S = [](I t) { return double(sn(t)) / U; };
    array<RayFace, 4> faces;
    int n = 0;
    for (Arc a : s.ray) {
      I m = a.mid();
      double dx = C(m), dy = S(m), b = dx * x + dy * y;
      double r = sqrt(max(0., 1. - x * x - y * y + b * b)) - b;
      double xx = x + dx * r, yy = y + dy * r;
      auto arg = [&](double p, double q) {
        if (!isfinite(p) || !isfinite(q) || (!p && !q))
          return m;
        double angle = atan2(q, p) * double(N) / 6.283185307179586;
        return abs(angle) < N ? I(angle) : m;
      };
      I t = arg(xx - z * C(l), yy + z * S(l));
      I u = arg(xx - x * C(2 * l) + y * S(2 * l),
                yy + x * S(2 * l) + y * C(2 * l));
      faces[n++] = {{co(t + l) - f, -co(t), -sn(t), -U - 24},
                    -Circle::low(a + (-t))};
      faces[n++] = {
          {-f, co(u + 2 * l) - co(u), -sn(u + 2 * l) - sn(u), -U - 32},
          -Circle::low(a + (-u))};
    }
    for (auto a : faces)
      if (a.w >= 0)
        return false;
    Why e = start;
    // Only a disjunction which cuts away the proposal is useful.
    int hi = -1;
    double val = 1e12;
    for (int j = 0; j < 29; j++) {
      auto &v = s.faces[j];
      if (v.w > 0) {
        double q = -double(c.eval(v.b)) / double(v.w);
        if (q < val)
          val = q, hi = j;
      }
    }
    if (hi < 0)
      return false;
    for (auto a : faces)
      if (c.eval(stalled(a, s.faces[hi])) <= SLACK * W)
        return false;
    for (auto b : s.faces)
      if (b.w > 0)
        for (auto a : faces) {
          Cut v = stalled(a, b);
          if (c.eval(v) <= SLACK * W)
            return false;
          if (p.range(v).first <= 0)
            e.v.push_back(v);
        }
    e.reduce(p);
    if (best.v.empty() || e.v.size() < best.v.size())
      best.v.swap(e.v);
    return true;
  };
  int first = lastSpin;
  for (int k = -1; k < int(spinData.size()); k++) {
    if (k == first)
      continue;
    int i = k < 0 ? first : k;
    if (test(getSpin(i))) {
      lastSpin = i;
      found = true;
      if (best.v.size() < 2)
        break;
    }
  }
  return found;
}
