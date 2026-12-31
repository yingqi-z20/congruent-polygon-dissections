// Independent comparison in unrotated coordinates. For each chosen
// direction compute the last common radius inside the mother polygon.
#define SPIN
#define main sweep_main
#include "fast.cpp"
#undef main
#include <complex>
#include <random>
using C = complex<long double>;
static C rot(long double angle) {
  return polar(1.0L, angle * (2 * acosl(-1.0L) / N));
}
static int directTest(const Model &m, const CenterPoint &c, I a, I b, bool wrap,
                      I f) {
  long double l = m.forms[0].ell * D2;
  C v = C(c.b, c.c) * rot(l) / (long double)W;
  C yc = C(c.a, 0) / (long double)W;
  long double radius = 1 - real(yc) * f / U;
  long double H0 = real(rot(D2));
  int mask = 0;
  array<C, 29> outer;
  for (int j = 0; j < 29; j++)
    outer[j] = rot((1 - m.e) * D2 + j * F);
  for (int k = -8; k <= 8; k++) {
    C t = rot(l + k * D2 + (a + b - (wrap ? N : 0)) / 2.L);
    C u = t * rot(-a - b);
    long double r = 10;
    for (auto normal : outer) {
      long double distance = H0 - real(v * conj(normal));
      if (distance <= 0)
        return 0;
      for (auto dir : {t, u}) {
        long double projection = real(dir * conj(normal));
        if (projection > 0)
          r = min(r, distance / projection);
      }
    }
    bool ok = true;
    for (auto dir : {t, u}) {
      C z = v + r * dir;
      ok &= abs(z - yc) > radius && abs(z - conj(v)) > radius;
    }
    if (ok)
      mask |= 1 << (k + 8);
  }
  return mask;
}
int main() {
  mt19937 gen(290037);
  vector<Model> params;
  for (int j = 0; j <= 24; j++)
    for (int d = 1; d <= 13; d++)
      for (int i = int(chains(j, d).size()); i-- > 0;)
        params.emplace_back(j, d, i);
  ck(params.size() == 993);
  Poly p;
  CenterPoint cp(p);
  Gap g(2, {0, 0, 0});
  Search h(2, g);
  h.dom = &p;
  h.ctr = &cp;
  int cuts = 0, checks = 0, more = 0;
  for (int it = 0; it < 2400; it++) {
    const Model &m = params[gen() % params.size()];
    I a = F + gen() % (8 * F), b = a + F + gen() % (N - 2 * a - 2 * F);
    I l = gen() % N, width = gen() % (F / 3), G = gen() % N;
    Region V{{{a, b, F}, {a + width, b, F}, {a, b + width, F}}};
    Arc t{l, l + I(gen() % (F / 4))};
    Cover x(m, V, h);
    x.init(t, G, 0);
    cp.a = gen() % W;
    cp.b = I(gen() % (2 * W)) - W;
    cp.c = I(gen() % (2 * W)) - W;
    Why e;
    if (!x.spinGap(e))
      continue;
    cuts++;
    auto center = cp;
    for (int i = 0; i < 5; i++) {
      if (i) {
        auto jitter = [&]() { return I(gen() % (W / 5)) - W / 10; };
        cp.a = clamp(center.a + jitter(), 0LL, W);
        cp.b = center.b + jitter();
        cp.c = center.c + jitter();
      }
      bool test = true;
      for (auto z : e.v)
        test &= cp.eval(z) > 0;
      if (!i)
        ck(test);
      if (!test)
        continue;
      int mask = 131071;
      for (auto v : V.v) {
        mask &= directTest(m, cp, v.x, v.y, V.bounds(1, 1).mid() > N / 2,
                           Circle::slope(m.e, G));
        checks++;
      }
      ck(mask != 0);
      more += i != 0;
    }
  }
  ck(cuts > 50 && more > 50);
  cout << "cases 2400 active " << cuts << " additional " << more
       << " vertex tests " << checks << " failures 0\n";
}
