// A grid point is only a hint for a contradictory list of observations.
// At the centre of the box, pull the chosen half-planes back to the root
// plane. Try to move the root to the interior of the resulting polygon.
// No branch is certified by floating point clipping or by the grid.
struct Crop {
  struct Cut {
    C n;
    double rhs;
  };
  vector<Cut> rows;
  vector<C> input, output;
  Finder &f;
  Crop(Finder &f) : f(f) {}
  void setup() {
    rows.clear();
    C rot[12], shift[12];
    for (int i = 0; i < 12; i++) {
      C z = f.t[(i / 3) % 2] * conj(f.w[i % 3]);
      rot[i] = f.r[((i / 3) % 2) ^ (i / 6)];
      shift[i] = i < 6 ? z : -rot[i] * z;
    }
    // exterior half-spaces first
    for (int pass = 0; pass < 2; ++pass)
      for (auto t : f.obs)
        if (t.need == pass) {
          must(0 <= t.k && t.k < 3);
          if (!t.need)
            must(0 <= t.plane && t.plane < f.n);
          C a = f.w[t.k], v = f.c;
          for (K code = t.id; code; code /= 16) {
            int i = int(code % 16) - 1;
            must(0 <= i && i < 12);
            v += a * shift[i];
            a *= rot[i];
          }
          v -= a * f.c;
          if (!t.need)
            rows.push_back(
                {-a * f.normals[t.plane], real(v * f.normals[t.plane]) - f.ap});
          else
            for (int k = 0; k < f.n; k++)
              rows.push_back({a * f.normals[k], f.ap - real(v * f.normals[k])});
        }
  }
  bool clip(double d, Point &z) {
    input = {{-1, -1}, {1, -1}, {1, 1}, {-1, 1}};
    for (auto t : rows) {
      double h = t.rhs - d;
      C b = input.back();
      double u = real(t.n * b) - h;
      output.clear();
      for (C a : input) {
        double v = real(t.n * a) - h;
        if ((v < 0) != (u < 0))
          output.push_back((v * b - u * a) / (v - u));
        if (v < 0)
          output.push_back(a);
        b = a;
        u = v;
      }
      if (output.empty())
        return false;
      swap(output, input);
    }
    C sum = 0;
    for (C c : input)
      sum += c;
    sum *= double(H) / input.size();
    z = {lround(real(sum)), lround(imag(sum))};
    return true;
  }
  I propose(I lo, Point &z) {
    setup();
    if (!clip(double(lo) / H, z))
      return 0;
    I hi = H / 8;
    while (lo + max(I(2), lo / 100) < hi) {
      I m = (lo + hi) / 2;
      if (clip(double(m) / H, z))
        lo = m;
      else
        hi = m;
    }
    return lo;
  }
  static int search(Cover &cover, const Box &b, I w, bool retry = false) {
    Box trial = b;
    if (w > 32)
      for (I &x : trial.d)
        x /= 4;
    cover.init(b, 0.);
    auto &s = cover.s;
    Crop crop(s);
    int level = -1;
    I high = 0;
    Cert best;
    auto test = [&](Point z, int d) {
      ++cover.attempt[d];
      I v = crop.propose(max(I(2), high), z);
      if (!v || abs(z.x) > H || abs(z.y) > H)
        return false;
      if (!cover.tab || cover.tab->a != b.m[3])
        cover.tab.reset(new Trig(cover.n, b.m[3]));
      Cert k;
      if (!k.make(*cover.tab, z, s.obs, trial))
        return false;
      I lo = 0, hi = H / 4;
      while (lo + 1 < hi) {
        I h = (lo + hi) / 2;
        Box y = b;
        y.d = {h, h, h, h / 2};
        if (k.covers(y))
          lo = h;
        else
          hi = h;
      }
      if (lo > high || level < 0)
        high = lo, best = std::move(k), level = d;
      return high > max(w * 5, H / 900);
    };
    int cap = retry ? 640 : w <= 256 ? 192 : w <= 1024 ? 112 : 56;
    for (double eps : {0., .17, .4, .65}) {
      if (!retry && eps > 0.)
        break;
      for (int N :
           {24, 36, 56, 64, 84, 112, 148, 192, 240, 304, 384, 480, 640}) {
        if (N > cap)
          break;
        Space sp(s);
        sp.go(N, MAXD, eps / N, retry ? 900 : 90, test);
        if (level > 0)
          break;
      }
      if (level > 0)
        break;
    }
    if (level <= 0)
      return 0;
    bool ok = best.covers(b);
    cover.remember(best.seed, level);
    cover.known.push_front(std::move(best));
    if (cover.known.size() > 256)
      cover.known.pop_back();
    ++cover.made;
    ++cover.hits[level];
    return ok ? 2 : 1;
  }
};
