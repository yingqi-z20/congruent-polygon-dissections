// Included inside Cover after rays.hpp. On either reflection axis, if a
// point belonged to a competitor i of X, every image j of its preimage
// would have to be in P. Select one separating normal per competitor.
struct ImageAxis {
  using Faces = vector<RayFace>;
  array<Faces, 4> block;
};
array<ImageAxis, 4> imageAxes;
bool imagesReady = false;
void prepareImages() {
  if (!preparedLines)
    prepareLines();
  ck(M.d >= 5 && h.G <= N / 2 && M.forms.size() == 1 && ell == M.forms[0].ell);
  const I l = ell * D2;
  // Doubled angles A*a+B*b+T*t+K. Collect shared parameters first.
  struct Angle {
    int a, b, t;
    I k;
    Angle operator-(Angle q) const {
      return {a - q.a, b - q.b, t - q.t, k - q.k};
    }
    Angle operator*(int m) const { return {a * m, b * m, t * m, k * m}; }
  };
  auto bound = [&](Angle x) {
    Arc v = V.bounds(x.a, x.b);
    return Arc{divfloor(v.l + min(x.t * h.t.l, x.t * h.t.r) + x.k, 2),
               -divfloor(-v.r - max(x.t * h.t.l, x.t * h.t.r) - x.k, 2)};
  };
  const Angle ang[5] = {{2, 0, 0, 0},
                        {0, -2, 0, 0},
                        {0, 0, 0, 0},
                        {0, 0, -2, 2 * l},
                        {0, 0, 2, -2 * l}};
  const int orient[5] = {1, 1, -1, 1, -1};
  auto low = [](Arc q) { return Circle::low(q); };
  auto high = [&](Arc q) { return -low(q + N / 2); };
  I scale = 1024;
  I slope =
      ((co(M.d * D2) + 2) * scale + sn(M.d * D2) - 3) / (sn(M.d * D2) - 2);
  ck(0 <= slope && slope <= 2 * scale);
  for (int k = 0; k < 4; k++) {
    auto &ax = imageAxes[k];
    Angle dir{k < 2 ? -1 : 0, k < 2 ? 0 : 1, -2, 2 * l + (k % 2) * N};
    for (int i : {0, 1, 2, 4}) {
      auto &list = ax.block[i == 4 ? 3 : i];
      list.clear();
      for (int j = 0; j < 5; j++)
        if (i != j) {
          int parity = orient[i] * orient[j];
          Angle u = ang[i] - ang[j] * parity;
          Arc n0 = bound(u), d0 = bound(dir - u);
          for (int m = 0; m < 29; m++) {
            I n = (1 - M.e) * D2 + m * F;
            Arc q = n0 + parity * n;
            I w = -low(d0 + (-parity * n));
            if (w >= -3 * U / 4)
              continue;
            // H-pi_n(C_j)-pi_q(tau-C_i)-rho*cos(dir-q)<0.
            I a = (i < 3 ? high(q) : 0) - (j < 3 ? co(n) : 0);
            I x = -low(q + (-l));
            I ymin = -high(q + (-l - N / 4)), ymax = -low(q + (-l - N / 4));
            if (i == 4) {
              x += high(q + l);
              ymin -= high(q + (l - N / 4));
              ymax -= low(q + (l - N / 4));
            }
            I y = (ymin + ymax) / 2;
            ck(ymin <= y && y <= ymax);
            x += (slope * max(ymax - y, y - ymin) + scale - 1) / scale;
            if (j == 3) {
              x -= co(n - l);
              y -= sn(n - l);
            } else if (j == 4) {
              x -= co(n + l);
              y += sn(n + l);
            }
            if (max({abs(a), abs(x), abs(y)}) > 3 * U)
              continue;
            list.push_back({{a, x, y, -H() - 20}, w});
          }
        }
    }
  }
  imagesReady = true;
}
bool imageGap(Why &best) {
  if (M.forms.size() != 1 || h.radial || DIRECT || M.d < 5 || h.G > N / 2)
    return false;
  if (!imagesReady)
    prepareImages();
  auto &c = *h.ctr;
  auto &p = *h.dom;
  bool found = false;
  Why e;
  auto candidate = [&](Cut k) {
    if (max({abs(k.x), abs(k.y), abs(k.z)}) > 4 * U || c.eval(k) <= SLACK * W)
      return false;
    if (p.range(k).first <= 0)
      e.v.push_back(k);
    return true;
  };
  auto ray = [&](int k) {
    auto &s = lineData[k];
    e.v.clear();
    I v = 0, d = 0;
    for (auto b : s.faces) {
      if (!candidate(-b.b))
        return false;
      if (b.w > 0) {
        I y = -c.eval(b.b);
        if (!d || Z(y) * d < Z(v) * b.w) {
          v = y;
          d = b.w;
        }
      }
    }
    if (!d)
      return false;
    for (auto &list : imageAxes[k].block) {
      // Choose the smallest sufficient lower bound at this test point.
      const RayFace *f = nullptr;
      I x = 0;
      for (auto &a : list) {
        I y = c.eval(a.b);
        if (!f || Z(y) * (-f->w) < Z(x) * (-a.w)) {
          f = &a;
          x = y;
        }
      }
      if (!f || Z(x) * d >= Z(v) * (-f->w))
        return false;
      for (auto b : s.faces)
        if (b.w > 0 && !candidate(stalled(*f, b)))
          return false;
    }
    return true;
  };
  for (int k = 0; k < 4; k++)
    if (ray(k)) {
      found = true;
      e.reduce(p);
      if (best.v.empty() || e.v.size() < best.v.size())
        best.v.swap(e.v);
      if (best.v.size() < 2)
        break;
    }
  return found;
}
