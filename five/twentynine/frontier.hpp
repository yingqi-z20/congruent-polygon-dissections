// Included inside Cover. A false return from liftedPaths always means
// that the original domain must be discarded, independently of proposals.
struct LiftRule {
  int a, b, span[29];
};
static const LiftRule *liftRule(int a, int b, int gap) {
  static constexpr LiftRule table[] = {
#include "frontier.inc"
  };
  static constexpr LiftRule odd[] = {
#include "frontier1.inc"
  };
  for (auto &q : gap ? odd : table)
    if (q.a == a && q.b == b)
      return &q;
  return nullptr;
}
// Both the Y orbit at the complete vertex and an X orbit have to
// admit cycles. A short, non-proportional pair precludes small c,
// then precludes a small translation of X.
bool rejectSmallTranslation() const {
  auto a = V.bounds(1, 0), b = V.bounds(0, 1);
  int A = (a.mid() + D2) / F, B = (b.mid() + D2) / F;
  if (A < 1 || A >= B || B > M.J || b.r > 9 * D2 ||
      max({A * F - a.l, a.r - A * F, B * F - b.l, b.r - B * F}) > F / 16)
    return false;
  int g = gcd(A, B);
  auto z = V.bounds(B, -A);
  return (A - B) % (6 * g) || gcd(A / g, 6) != 1 || gcd(B / g, 6) != 1 ||
         z.l > 0 || z.r < 0;
}

// If a whole interval of possible endpoints is inside the gap except
// for zero, nonzero residue modulo 2 or 3 rules out this many steps.
static bool stepGap(const Region &v, int j) {
  auto a = v.bounds(1, 0), b = v.bounds(0, 1), d = v.bounds(1, 1);
  auto test = [&](Arc u, Arc w, int modulus) {
    I pos = (j + 1) * F, neg = j % 2 == 0 ? F : 0;
    auto misses = [](Arc q, I l, I r) {
      I k = mod(q.l + l, N);
      if (l && k && k + q.width() < l + l)
        return true;
      k = mod(q.l, N);
      return k + q.width() < r;
    };
    for (int m = 1; m <= 29; m++)
      if (m % modulus) {
        bool up = true, down = true;
        for (int i = 0; i <= m && (up || down); i++) {
          Arc q{u.l * (m - i) + w.l * i, u.r * (m - i) + w.r * i};
          // For J>0 use separate contact orbits for E(1,1) and E(J+1,0).
          if (!j) {
            up &= misses(q, neg, pos);
            down = false;
          } else {
            up &= misses(q, 0, pos);
            down &= misses(-q, 0, pos);
          }
        }
        if (up || down)
          return true;
      }
    return false;
  };
  return test(a, -b, 2) || test(a, -d, 3) || test(-b, d, 3);
}
vector<Why> frontCuts;
I carryBound = -1;
// A change of the nearest integer not prescribed by A,-B requires
// crossing a half integer. Include both choices in every tie.
I carryLimit(int A, int B, Arc a, Arc b) {
  if (carryBound >= 0)
    return carryBound;
  carryBound = Z0 / 384;
  if (M.e)
    return carryBound;
  I bound = Z0;
  Arc x = a + (-A * F), y = (-b) + B * F;
  Arc u{min({0LL, -x.r, -y.r}), max({0LL, -x.l, -y.l})};
  for (int k = 0; k < 29; k++) {
    I low = 0;
    auto row = [&](int j, Arc shift) {
      I r = max(-shift.l, shift.r);
      if (r >= D2)
        return;
      I v = co(r) - 2;
      low = max(low, Center::linear(v - H() - 2, v - co(j * F + D2) + 2).l);
    };
    row(k, u);
    row(k + A, u + x);
    row(k - B, u + y);
    bound = min(bound, low);
  }
  return carryBound = max(bound, carryBound);
}
// Upper bound on displacement from the integer of an occupied position,
// on the specified side. Use the closer of the two adjacent normals.
static I spread(int k, int dir, int e, I limit) {
  if (k % 29 == 0)
    return 0;
  I c0 = min(co((2 * k + dir - e) * D2), co((2 * k + dir + e) * D2)) - 2;
  for (I x = F / 32; x < D2; x += F / 32)
    if (Z0 * (co(D2 - x) - 2 - (H() + 2)) > limit * (U - c0))
      return x;
  return D2;
}
bool liftedPaths(Center center) {
  frontCuts.clear();
  auto a = V.bounds(1, 0), b = V.bounds(0, 1);
  int A = (a.mid() + D2) / F, B = (b.mid() + D2) / F;
  if (max({A * F - a.l, a.r - A * F, B * F - b.l, b.r - B * F}) > F / 4)
    return true;
  I limit = carryLimit(A, B, a, b);
  if (center.l >= limit)
    return true;
  bool small = center.r < limit;
  if (h.radial && !small)
    return true;
  auto add = [&](Why &w) {
    if (!small)
      w.add({-U, 0, 0, -limit * (U / Z0)});
    frontCuts.push_back(w);
    return !w.v.empty();
  };
  Why only;
  if ((A + B) % 29 == 0 || (A + 2 * B) % 29 == 0 || (2 * A + B) % 29 == 0)
    return add(only);
  auto rule = liftRule(A, B, M.e);
  if (!rule || M.d < 5 || h.G > N / 2)
    return true;
  int e = M.e;
  for (int k = 0; k < 29; k++) {
    int m = rule->span[k];
    if (m == 29)
      return add(only);
    if (m < 14 || rule->span[(k + 28) % 29] >= m + 1)
      continue;
    int l = k + m, r = k + 28;
    I low = l * F - spread(l, -1, e, limit) - e * D2 - h.t.r;
    I high = r * F + spread(r, 1, e, limit) + e * D2 - h.t.l;
    if (high - low > N / 2 || high < low)
      continue;
    // Eliminate the two displacement coordinates using the endpoints.
    // This remains strict even when c,x,y tend to zero together.
    I f = Circle::slope(e, h.G);
    Arc all{low, high};
    I cosine = Circle::low(all);
    if (f > 0 && cosine > 0 && all.forbidden(M.d * D2) &&
        f * cosine > (co(M.d * D2) + 2) * (co(e * D2) + 2))
      return add(only);
    // Both endpoint projections > c cos(e*pi/29) imply the same
    // strict inequality on the entire intervening short circular arc.
    if (co(low) < -U / 4 || co(high) < -U / 4)
      continue;
    Why w;
    for (I angle : {low, high}) {
      I q = -co(e * D2), x = co(angle), y = sn(angle);
      if (h.radial)
        w.add(Circle::form(q, x, y));
      else
        w.add({q, x, y, 32});
    }
    if (!add(w))
      return false;
  }
  return true;
}
bool liftFailure(const CenterPoint &center, const Poly &p, Why &best) {
  for (auto &w : frontCuts) {
    bool pass = false;
    for (auto &c : w.v)
      if (center.eval(c) <= SLACK * W) {
        pass = true;
        break;
      }
    if (pass)
      continue;
    Why z;
    for (auto &c : w.v)
      if (p.range(c).first <= 0)
        z.add(c);
    z.reduce(p);
    if (best.v.empty() || best.v.size() > z.v.size())
      best = z;
    if (best.v.size() <= 1)
      return true;
  }
  return false;
}
