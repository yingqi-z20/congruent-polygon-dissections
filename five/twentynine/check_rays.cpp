// Development cross-check only. The cover itself uses integer inequalities.
#define main sweep_main
#include "fast.cpp"
#undef main
#include <complex>
#include <random>
using C = complex<long double>;
static C rot(long double angle) {
  return polar(1.0L, angle * (2 * acosl(-1.0L) / N));
}
static int directTest(const Model &m, const CenterPoint &c, I a, I b, I t,
                      I f) {
  // Original coordinates (the verifier uses rotated coordinates).
  C v = C(c.b, c.c) * rot(m.forms[0].ell * D2) / (long double)W;
  C u = rot(m.forms[0].ell * D2 - t);
  C yc = C(c.a, 0) / (long double)W;
  long double radius = 1 - (long double)f / U * real(yc);
  long double H0 = real(rot(D2));
  int mask = 0, k = 0;
  for (I angle : {-a, b}) {
    C dir = u * rot(angle / 2.L);
    for (int sign : {1, -1}) {
      C d = dir * (long double)sign;
      long double r = 10;
      for (int i = 0; i < 29; i++) {
        C n = rot((1 - m.e) * D2 + i * F);
        long double cos0 = real(d * conj(n));
        long double delta = H0 - real(v * conj(n));
        if (delta <= 0)
          return 0;
        if (cos0 > 0)
          r = min(r, delta / cos0);
      }
      C z = v + r * d;
      if (abs(z - yc) > radius && abs(z - conj(v)) > radius)
        mask |= 1 << k;
      k++;
    }
  }
  return mask;
}
int main() {
  mt19937 gen(291260);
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
  for (int it = 0; it < 4800; it++) {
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
    if (!x.lineGap(e))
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
      int mask = 15;
      for (auto v : V.v)
        for (auto k : {t.l, t.mid(), t.r}) {
          mask &= directTest(m, cp, v.x, v.y, k, Circle::slope(m.e, G));
          checks++;
        }
      ck(mask != 0);
      more += i != 0;
    }
  }
  ck(cuts > 500 && more > 500);
  cout << "cases 4800 active " << cuts << " additional " << more
       << " vertex tests " << checks << " failures 0\n";
}
