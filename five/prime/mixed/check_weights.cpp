// Integer verifier for the trigonometric-polynomial part of 单角权重.md.
// No LP solver and no floating point. Read the prefix-coded trees on stdin.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
namespace {
using I = int64_t;
using J = __int128_t;
using Box = array<I, 6>;
constexpr I F = I(1) << 48;
constexpr I P = 884279719003555LL; // nearest integer to pi*F
constexpr I DEG = 1000000LL << 22;
constexpr int MAXN = 48;
constexpr I D0 = 180 * DEG;
constexpr I err = 250000; // < 9e-10, used only in the angle cuts
I total = 0, level = 0, serial = 0, trials = 0, least = 100 * F;
I countKind[7] = {};
int high = 0;
bool angular = false, mid = false;
Box current{};

void require(bool good, const char *message) {
  if (!good) {
    cerr << "node " << total << " root " << serial << " box";
    for (auto x : current)
      cerr << " " << x;
    cerr << " / " << DEG << " " << message << "\n";
    throw runtime_error(message);
  }
}
I readInt() {
  I z = 0;
  require(bool(cin >> z), "unexpected end");
  return z;
}
I mul(I a, I b) { return I(J(a) * b / F); }
I divUp(J a, I b) { return I((a + b - 1) / b); }
I up(I a, I b) { return divUp(J(a) * b, F); }
I sq(I x) { return up(x, x); }
I radUp(I a) { return divUp(J(a) * (P + 1), D0); }
I ratio(I x) { return I(J(x) * F / (90 * DEG)); }

I cs(I a) {
  // a is in degrees times DEG. Work in a quadrant.
  a = abs(a % (2 * D0));
  if (a > D0)
    a = 2 * D0 - a;
  I sign = (a > D0 / 2 ? -1 : 1);
  if (sign < 0)
    a = D0 - a;
  I x = I(J(P) * a / D0), z = mul(x, x), term = F, s = F;
  for (int k = 1; k <= 15; k++) {
    term = -mul(term, z) / ((2 * k - 1) * 2 * k);
    s += term;
  }
  return sign * clamp<I>(s, 0, F);
}
I sn(I a) { return cs(90 * DEG - a); }
I ex(I z) {
  // exp(-z), 0 <= z <= 33. The output is within 5000/F.
  I x = z / 64, term = F, s = F;
  for (int k = 1; k <= 16; k++) {
    term = -mul(term, x) / k;
    s += term;
  }
  s = clamp<I>(s, 0, F);
  for (int i = 0; i < 6; i++)
    s = mul(s, s);
  return s;
}
I posUp(I z) {
  require(0 <= z && z <= 2 * F, "exponent error bound outside range");
  I v = ex(z) - 5000;
  require(v > F / 10, "lower exponential");
  return divUp(J(F) * F, v);
}

void cut(Box z, int k) {
  I a = z[0], b = z[1], c = z[2], d = z[3], e = ratio(z[4]), f = ratio(z[5]);
  // Every given parameter satisfies U <= l and U <= 90 - 2*l.
  if (k == 1) {
    require(a >= 36 * DEG || c > b || 2 * a + c > 90 * DEG ||
                mul(e, F + 2 * cs(b)) > F + err,
            "coarse angle");
  } else if (k == 2) {
    require(sn(d) + err < mul(e, sn(2 * a - d)) ||
                sn(b - c) + err < mul(e, sn(a + c)),
            "sine cut");
  } else if (k == 3) {
    I D = sn(d) - mul(e, sn(a + c));
    I R = mul(e, min(sn(a + 3 * c), sn(b + 3 * d)));
    auto lower = [&](I ang) {
      I u = cs(min(D0, ang));
      return min(-mul(e, u), -mul(f, u));
    };
    I V = cs(min(D0, b + 4 * d)) + max(lower(4 * c), lower(2 * a + 4 * c));
    require(D + err < min(R, V), "three directions");
  } else if (k == 4) {
    I h = readInt();
    require(0 <= h && h <= 36000000, "angle sample");
    I y = h * (DEG / 1000000);
    require(y <= a && (y <= c || sn(y - c) + err < mul(e, sn(2 * a - y + c))),
            "sample not forced");
    require(mul(f, cs(y)) + err < min(cs(3 * b - y), -cs(4 * a - y)),
            "two empty rows");
  } else {
    // Separate rational check in check_small_weights.py.
    require(k == 5 && a >= 18 * DEG && d <= 2 * DEG, "rescaled part");
  }
}
struct Poly {
  int n;
  I t;
  array<I, MAXN + 1> w;
  I value(I a) const {
    I h = cs(a);
    I x = F, y = h, s = w[0] + mul(w[1], y);
    for (int i = 2; i <= n; i++) {
      I z = mul(2 * h, y) - x;
      s += mul(w[i], z);
      x = y;
      y = z;
    }
    return s;
  }
  // Error for each of the five uncombined contributions. Interpolate
  // on the four coordinates (theta, l, U, x), not on the exponentials.
  array<I, 3> uncertainty(Box z, I m) const {
    I dl = radUp(z[1] - z[0]), du = radUp(z[3] - z[2]);
    I dx = divUp(J(F) * (z[5] - z[4]), 90 * DEG);
    I r = up(t, divUp(J(F) * z[5], 90 * DEG));
    I dt = divUp(P + 1, m);
    I l0 = posUp(up(t, dx) + up(r, dl + dt));
    I l1 = posUp(up(t, dt));
    array<I, 3> out{};
    for (int i = 0; i <= n; i++) {
      I nk = i * F;
      I g = sq(nk + r) + r, h = sq(nk + t) + t;
      I o = sq(up(t, dx)) + up(g, sq(dt));
      I b = o + up(g, sq(dl));
      I v = up(h, sq(dt)) + sq(up(nk, du));
      I a = abs(w[i]) + 1;
      out[0] += divUp(up(a, up(o, l0)), 8);
      out[1] += divUp(up(a, up(b, l0)), 8);
      out[2] += divUp(up(a, up(v, l1)), 8);
    }
    require(*max_element(out.begin(), out.end()) <= 2 * F,
            "curvature too large");
    return out;
  }
};
// If x=0 and the two outer exponentials have different directions,
// the box coordinates are l, u and rho. All three are angles.
void angularProof(Box z, const Poly &b, I m) {
  I dl = radUp(z[1] - z[0]), du = radUp(z[3] - z[2]), dr = radUp(z[5] - z[4]);
  I dt = divUp(P + 1, m);
  I k = posUp(up(b.t, dr + dt));
  I e0 = 0, e1 = 0;
  for (int i = 0; i <= b.n; i++) {
    I nk = i * F;
    I a = abs(b.w[i]) + 1;
    I y = up(sq(nk), 3 * sq(dt) + 2 * sq(dl));
    I x = up(sq(nk + b.t) + b.t, sq(dt) + sq(dr)) + sq(up(nk, du));
    e0 += divUp(up(a, y), 8);
    e1 += divUp(up(a, up(k, x)), 8);
  }
  require(e0 <= 2 * F && e1 <= 2 * F, "angular curvature");
  for (I j = 0; j <= m; j++) {
    I y = I(J(j) * D0 / m);
    I base = 4 * F;
    for (I l : {z[0], z[1]})
      base = min(base,
                 b.value(y) + b.value(y + D0 - l) + b.value(y - D0 + l) - e0);
    for (I rho : {z[4], z[5]}) {
      I a = -mul(b.t, cs(y - rho)), h = -mul(b.t, cs(y + rho));
      I shift = max({a, h, I(0)});
      for (I u : {z[2], z[3]}) {
        I v = u - D0 / 2 - rho;
        I gap = mul(ex(shift), base) + mul(ex(shift - a), b.value(y + v) - e1) +
                mul(ex(shift - h), b.value(y - v) - e1);
        require(gap > F / 1000000, "angular weighted coefficient");
        least = min(least, gap);
        trials++;
      }
    }
  }
}
void polynomial(Box z) {
  I ticks = readInt(), m = readInt(), n = readInt();
  require(ticks >= 1 && ticks <= 64 && m >= 100 && m <= 4096 && n >= 1 &&
              n <= MAXN,
          "polynomial data");
  Poly b{};
  b.n = int(n);
  b.t = ticks * (F / 4);
  I sum = 0;
  for (int i = 0; i <= n; i++) {
    I q = readInt();
    require(-100000000 <= q && q <= 100000000, "coefficient range");
    sum += abs(q);
    b.w[i] = I(J(q) * F / 100000000);
  }
  require(sum <= 100010000 && b.w[0] < 0, "weight mean or norm");
  high = max(high, int(n));
  if (angular)
    return angularProof(z, b, m);
  auto e = b.uncertainty(z, m);
  I x0 = ratio(z[4]), x1 = ratio(z[5]);
  for (I j = 0; j <= m; j++) {
    I y = I(J(j) * D0 / m);
    I s0 = b.value(y) - e[0], ext = 4 * F;
    for (I u : {z[2], z[3]}) {
      I v = D0 / 2 - u;
      ext = min(ext, b.value(y + v) + b.value(y - v) - 2 * e[2]);
    }
    I c = cs(y), d = -mul(b.t, c);
    for (I l : {z[0], z[1]}) {
      I a = y + D0 - l, h = y - D0 + l;
      I s1 = b.value(a) - e[1], s2 = b.value(h) - e[1];
      I c1 = cs(a), c2 = cs(h);
      for (I x : {x0, x1}) {
        I r = mul(x, b.t), a0 = mul(r, c), a1 = mul(r, c1), a2 = mul(r, c2);
        I shift = max({a0, a1, a2, d});
        I gap = mul(ex(shift - a0), s0) + mul(ex(shift - a1), s1) +
                mul(ex(shift - a2), s2) + mul(ex(shift - d), ext);
        require(gap > F / 1000000, "nonpositive weighted coefficient");
        least = min(least, gap);
        trials++;
      }
    }
  }
}
void tree(Box z, I depth) {
  current = z;
  ++total;
  level = max(level, depth);
  require(depth <= 22, "tree depth");
  I k = readInt();
  require(-3 <= k && k <= 5, "invalid node");
  if (k < 0) {
    int i = 2 * (-k - 1);
    require((z[i + 1] - z[i]) % 2 == 0 && z[i] < z[i + 1], "midpoint");
    I y = (z[i] + z[i + 1]) / 2;
    Box left = z;
    left[i + 1] = y;
    z[i] = y;
    tree(left, depth + 1);
    tree(z, depth + 1);
  } else {
    ++countKind[k];
    if (k == 0)
      polynomial(z);
    else if (mid)
      require(k == 1 && (z[2] > z[1] || -2 * z[5] > z[1]), "middle range");
    else if (angular)
      require(k == 1 && (z[2] > z[1] || 2 * max(z[4], -z[5]) > 3 * z[1]),
              "angular range");
    else
      cut(z, int(k));
  }
}
} // namespace
int main(int argc, char **argv) {
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  mid = argc == 2 && string(argv[1]) == "mid";
  require(argc == 1 || mid || (argc == 2 && string(argv[1]) == "angular"),
          "arguments");
  angular = argc == 2;
  if (mid) {
    // All breakpoints in units of one quarter degree.
    constexpr I K = DEG / 4;
    vector<I> ell = {45, 60, 70, 78, 82, 90, 100};
    vector<I> low = {0, 2, 10, 20, 40, 60, 80, 100};
    for (size_t i = 1; i < ell.size(); ++i) {
      vector<I> rho = {-50, -40, -30, -20};
      if (ell[i] == 100)
        rho.push_back(-14);
      else
        rho.insert(rho.end(), {-10, -2, 0});
      for (size_t j = 1; j < low.size(); ++j)
        for (size_t k = 1; k < rho.size(); ++k) {
          if (ell[i] == 82 && low[j] == 2 && rho[k] == 0)
            continue;
          tree({K * ell[i - 1], K * ell[i], K * low[j - 1], K * low[j],
                K * rho[k - 1], K * rho[k]},
               0);
          serial++;
        }
    }
  } else if (angular) {
    I a = D0 / 16;
    tree({0, a, 0, a, -3 * a / 2, 3 * a / 2}, 0);
    serial++;
  } else
    for (I a = 0; a < 36; a += 3)
      for (I c = 0; c < 30; c += 3)
        for (I e = 0; e < 36; e += 6) {
          tree({a * DEG, (a + 3) * DEG, c * DEG, (c + 3) * DEG, e * DEG,
                (e + 6) * DEG},
               0);
          serial++;
        }
  string extra;
  require(!(cin >> extra) && cin.eof(), "unused data");
  cout << "roots " << serial << " nodes " << total << " max depth " << level
       << "\n";
  cout << "polynomials " << countKind[0] << " highest harmonic " << high
       << " other leaves";
  for (int i = 1; i <= 5; i++)
    cout << " " << countKind[i];
  cout << "\ncorner checks " << trials << " minimum scaled margin (1/2^48) "
       << least << "\n";
}
