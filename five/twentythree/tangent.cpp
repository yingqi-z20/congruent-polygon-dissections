#include "penta.hpp"
using namespace Tangent;
using Cuts = vector<Forms>;
// The exceptional chart uses the sign of c/x-C_11/H and of t-1.
constexpr I divS = 8;
int signC, signT, inner;
struct Site {
  bool ok = true;
  Cuts cuts;
  vector<pair<Forms, Forms>> other;
  void add(Forms f) {
    bound(f);
    cuts.push_back(f);
  }
};
inline I cs(int u) { return co(u * D2) / (U / K); }
inline I ss(int u) { return sn(u * D2) / (U / K); }
// C=c/x, Y=Im(v)/x, (A,B,T)=(K/scale)*kappa*(alpha,beta,tau)/x, x=Re(v).
// At the secondary center we use C=abs(c/x-C_11/H)/S and divide all
// four other coordinates by the same L1 radius S.
struct Case : Logic {
  int J, aa, bb, twice, den, dt, d, twoG, Ycount;
  I ban;
  int limb, at;
  bool full(int g) {
    return d == 10 && J == 0 && abs(at) == 12 && 2 * dist0(at + g) >= twoG;
  }
  struct Rect {
    I ell, al, ar, bl, br, tl, tr, ql, qr, yl, yr;
    Forms inv(int side) const {
      I k = side % 2 ? -1 : 1;
      I v = k * (side == 0 ? ql : side == 1 ? qr : side == 2 ? yl : yr);
      return {(side < 2 ? k * F : 0) - v, side < 2 ? 0 : k * F, 0, 0, 0, -v};
    }
  };
  vector<Rect> hist;
  void lookup(int ell) {
    static const Rect cert[] = {
#include "directions.inc"
    };
    if (!ell || inner)
      return;
    ck(F % den == 0 && F % dt == 0);
    for (auto &z : cert)
      if (z.ell == ell && aa * F - F / den >= z.al &&
          aa * F + F / den <= z.ar && bb * F - F / den >= z.bl &&
          bb * F + F / den <= z.br &&
          mod(twice * D2 - F / dt - z.tl, N) + 2 * F / dt <= z.tr - z.tl)
        hist.push_back(z);
  }
  vector<vector<Site>> tab;
  Case(int r, int j, int a, int b, int t, int n, int m, int g2, int sl, int ell)
      : Logic(r, {}), J(j), aa(a), bb(b), twice(t), den(n), dt(m),
        d(j == 2 ? 9 : 10), twoG(g2), Ycount(0), limb(sl), at(ell) {
    ck(j >= 0 && j <= 2 && (t - j - d) % 2 == 0 && r >= 2 && r <= 9 &&
       n == 2048 && (m == 1024 || m == 2048) && g2 >= 2 && g2 <= 14);
    ck(aa >= 1 && bb >= aa && bb <= 13 && abs(t) <= 23);
    ck(!limb || (abs(limb) == 1 && !J &&
                 ((aa == 1 && bb == 12) || (aa == 5 && bb == 10))));
    ck(!inner || inner == 1);
    ck((!signC && !signT && !inner) ||
       (abs(signC) == 1 && abs(signT) == 1 && limb && aa == 1 && bb == 12));
    maxsteps = 2400;
    Model M(j, d);
    ck(int(M.B.size()) == d + 1);
    auto add = [&](int g, bool x) {
      auto &v = tab.emplace_back(cn);
      for (int u = 0; u < cn; u++)
        init_site(v[u], g, x, u);
    };
    for (int k : M.A) {
      ban = Circle::ban(j % 2, g2 * D2, d, k);
      add(-k, false);
      ++Ycount;
    }
    for (int g : M.B)
      add(g, true);
  }
  // Source x with nominal angle g/2. Image to y with a shift r/2 and
  // angular deviation ia+jb+kt, with conjugation e=-1.
  void image(Site &out, int g, bool x, int e, bool y, int r, int i, int j,
             int k) {
    I h = (abs(i) + abs(j)) * I(dt) + abs(k) * I(den);
    I cnt = I(den) * dt;
    ck((limb ? 80 : 32) * h <= cnt);
    for (int sig : {1, -1}) {
      int m = e * g + sig, w = m + r;
      Forms f{0, 0, sig * i, sig * j, sig * k, 0};
      if (y) {
        f[Y] += ss(w);
        f[X] += cs(w);
      } else
        f[C] += cs(w);
      if (x) {
        f[Y] -= e * ss(m);
        f[X] -= cs(m);
      } else
        f[C] -= cs(m);
      if (inner) {
        bool same = x == y ? dist0(m) == dist0(w)
                           : (dist0(x ? m : w) == 11 && dist0(x ? w : m) == 1);
        I lower = f[X] + divfloor(f[C] * cs(11), cs(1)) - 24;
        if (!same && lower < 0)
          continue;
        f[X] = (same ? 0 : min<I>(4 * K, lower * divS)) - 12;
        f[C] *= signC;
        // If a term is exceptional, keep both alternatives.
        Forms l = f, r0 = f;
        for (int k : {A, B, T}) {
          f[k] *= 32;
          l[k] *= 31;
          r0[k] *= 33;
        }
        bound(l);
        bound(r0);
        out.other.emplace_back(l, r0);
        f[X] -= divceil(K * max({abs(i), abs(j), abs(k)}), 32);
        out.add(f);
        continue;
      }
      if (limb) {
        Forms l = f, r = f;
        for (int k : {A, B, T}) {
          f[k] *= 32;
          l[k] *= 31;
          r[k] *= 33;
        }
        l[X] -= 12;
        r[X] -= 12;
        bound(l);
        bound(r);
        out.other.emplace_back(l, r);
      }
      f[X] -= 12;
      f[!x && !y ? C : X] -= divceil(3 * K * h, cnt);
      // Radial support by the circumscribed circle.
      if (sig == 1) {
        int m = e * g, w = m + r;
        Forms u{};
        if (y) {
          u[Y] += ss(w);
          u[X] += cs(w);
        } else
          u[C] += cs(w);
        if (x) {
          u[Y] -= e * ss(m);
          u[X] -= cs(m);
        } else
          u[C] -= cs(m);
        u[X] -= 12;
        u[y ? X : C] -= divceil(K * h * 3, cnt * 10);
        out.add(u);
      }
      out.add(f);
    }
  }
  void init_site(Site &s, int g, bool x, int u) {
    for (int q : cols[u]) {
      auto [i, j] = xy[q / 2];
      int w = 2 * (i * aa - j * bb);
      image(s, g, x, 1, false, w + (x ? twice : 0), i, -j, x);
      if (!x) {
        int k = mod(w / 2 + 11, 23) - 11;
        int m = -g;
        if (!k) {
          if ((i - j) % 6 || (aa == bb && i == j && i)) {
            s.ok = false;
            return;
          }
          s.add({0, 0, -i, j, 0, 0});
          s.add({0, 0, i, -j, 0, 0});
        }
        if (k > 0 && k <= m) {
          s.ok = false;
          return;
        }
        if (k == m + 1)
          s.add({0, 0, -i, j, 0, 0});
        if (!m && k == -1)
          s.add({0, 0, i, -j, 0, 0});
      }
    }
    int e = u % 2 ? -1 : 1;
    auto [i, j] = xy[u / 2];
    int w = e * 2 * (i * aa - j * bb);
    int l = x ? (e - 1) : -1;
    if (x && abs(limb) == 1) {
      if (e == -1 && !((w + l * twice - 2 * g) % 46) && full(g)) {
        s.ok = false;
        return;
      }
      if (e == 1 && !(w % 46)) {
        if ((i - j) % 6 || (aa == bb && i == j && i) || i * j < 0) {
          s.ok = false;
          return;
        }
        s.add({0, 0, i, -j, 0, 0});
        s.add({0, 0, -i, j, 0, 0});
      }
      if (e == -1 && !((w + l * twice) % 46) && limb * g < 0) {
        s.ok = false;
        return;
      }
    }
    if (!x) {
      int k = mod(w + e * g - twice + 23, 46) - 23;
      if ((abs(k) * D2 + F / 8) <= ban) {
        s.ok = false;
        return;
      }
      if (abs(k) * D2 == ban && k) {
        int z = k > 0 ? 1 : -1;
        s.add({0, 0, -z * e * i, z * e * j, z, 0});
      }
    }
    image(s, g, x, e, true, w + l * twice, e * i, -e * j, l);
  }
  vector<Site> *src = nullptr;
  Coords ctr;
  const Body *dom;
  Cuts why;
  void record(const Forms &z) {
    if (!dom->possible(z))
      return;
    if (find(why.begin(), why.end(), z) != why.end())
      return;
    why.push_back(z);
  }
  bool valid(int u) {
    const auto &s = (*src)[u];
    if (!s.ok)
      return false;
    Forms p;
    I m = 64 * W0;
    for (const auto &f : s.cuts) {
      I z = eval(f, ctr);
      if (z > m) {
        m = z;
        p = f;
      }
    }
    if (m == 64 * W0) {
      for (auto &[l, r] : s.other) {
        if (min(eval(l, ctr), eval(r, ctr)) <= 64 * W0)
          continue;
        for (auto &z : {l, r})
          record(z);
        return false;
      }
      return true;
    }
    record(p);
    return false;
  }
  bool dfs(int dep) {
    if (++visits > maxsteps || dep > 1200)
      return true;
    int best = 4, x = -1;
    for (int j = size - 1; j >= 0; j--) {
      int i = need[j];
      if (st[i] != 1)
        continue;
      for (int u : rows[i])
        if (!off[u] && !valid(u) && !forbid(u))
          return false;
      if (deg[i] < best) {
        best = deg[i];
        x = i;
        if (best == 1)
          break;
      }
    }
    if (x < 0)
      return true;
    auto pos = log.size();
    for (int u : rows[x])
      if (!off[u] && valid(u)) {
        if (occupy(u) && dfs(dep + 1))
          return true;
        back(pos);
      }
    return false;
  }
  bool test(int s) {
    src = &tab[s];
    why.clear();
    fill(off.begin(), off.end(), 0);
    fill(deg.begin(), deg.end(), 3);
    fill(st.begin(), st.end(), 0);
    visits = 0;
    log.clear();
    st[0] = st[1] = 1;
    need[0] = 0;
    need[1] = 1;
    size = 2;
    for (int j = 0; j < cn; j++)
      if (!(*src)[j].ok && !forbid(j))
        return false;
    if (s >= Ycount && (!valid(0) || !occupy(0)))
      return false;
    return dfs(0);
  }
  I nodes = 0, cap = 500000, tests = 0, maxv = 0, over = 0;
  bool pass(Body &b, int dep) {
    if (++nodes > cap || dep >= 300) {
      cerr << "limit " << dep << " planes " << b.p.size() << " maxv "
           << b.v.size() << endl;
      return true;
    }
    maxv = max(maxv, I(b.v.size()));
    ctr = b.center();
    dom = &b;
    Cuts best;
    I bestGap = 64 * W0;
    for (auto &z : hist) {
      I gap = I(1) << 60;
      for (int i = (z.ql == 0); i < 4; i++)
        gap = min(gap, eval(z.inv(i), ctr));
      if (gap <= bestGap)
        continue;
      bestGap = gap;
      best.clear();
      for (int i = (z.ql == 0); i < 4; i++)
        if (b.possible(z.inv(i)))
          best.push_back(z.inv(i));
      if (best.empty())
        return false;
    }

    if (best.empty())
      for (int s = 0; s < int(tab.size()); s++) {
        ++tests;
        if (test(s)) {
          over += visits > maxsteps;
          continue;
        }
        if (why.empty())
          return false;
        if (best.empty() || best.size() > why.size())
          best.swap(why);
        if (best.size() == 1)
          break;
      }
    if (best.empty()) {
      cerr << "candidate depth " << dep << " nodes " << nodes << " C Y A B T";
      for (int k = 0; k < 5; k++)
        cerr << " " << double(ctr[k]) / W0 / (k < 2 ? 1 : limb ? K / 32 : K);
      cerr << endl;
      return true;
    }
    sort(best.begin(), best.end(), [&](const Forms &u, const Forms &v) {
      return eval(u, ctr) > eval(v, ctr);
    });
    for (int i = 0; i < int(best.size()); i++) {
      auto f = best[i];
      if (i + 1 == int(best.size()))
        return b.clip(f) && pass(b, dep + 1);
      Body child = b;
      if (child.clip(f) && pass(child, dep + 1))
        return true;
      if (!b.clip(neg(f)))
        return false;
    }
    ck(false);
    return true;
  }
  bool top() {
    Body b;
    if (limb && !b.clip({0, -limb * K, 0, 0, 0, 0}))
      return false;
    if (inner) {
      // Normalized to |C|+|Y|+Ua+Ub+|Ut|=1 in the unscaled variables.
      if (!b.clip({0, 0, 0, 0, -32 * signT, 0}))
        return false;
      Forms z = {K, limb * K, 32, 32, 32 * signT, -K};
      if (!b.clip(z) || !b.clip(neg(z)))
        return false;
    } else {
      if (signC) {
        I l = K / divS + signC * cs(11) * K / cs(1) - 12;
        if (!b.clip({-signC * K, -limb * K, -32, -32, -signT * 32, l}))
          return false;
        if (!b.clip({-signC * K, 0, 0, 0, 0, l - K / divS}))
          return false;
        if (!b.clip({0, 0, 0, 0, -signT * 32, 0}))
          return false;
      }
      I f = Circle::slope(J % 2, twoG * D2) / (U / K);
      for (int z : {-1, 1})
        if (!b.clip({f, -z * ss(d), 0, 0, 0, -cs(d) - 12}))
          return false;
    }
    if (aa == bb && !b.clip({0, 0, 1, -1, 0, 0}))
      return false;
    if (J == 0 && aa == 1 && bb == 12) {
      if (!b.clip({0, 0, -1, 0, 0, 0}) || !b.clip({0, 0, 0, -1, 0, 0}))
        return false;
    }
    if ((J == 0 && aa == 5 && bb == 10) || aa == bb) {
      if (!b.clip({0, 0, 1, 0, 0, 0}) || !b.clip({0, 0, 0, 1, 0, 0}))
        return false;
    }
    for (int s = Ycount; s < int(tab.size()); s++)
      for (const auto &f : tab[s][0].cuts)
        if (!b.clip(f))
          return false;
    return pass(b, 0);
  }
};
int main(int argc, char **argv) {
  if (argc != 14)
    return 2;
  signC = atoi(argv[11]);
  signT = atoi(argv[12]);
  inner = atoi(argv[13]);
  Case y(atoi(argv[1]), atoi(argv[2]), atoi(argv[3]), atoi(argv[4]),
         atoi(argv[5]), atoi(argv[6]), atoi(argv[7]), atoi(argv[8]),
         atoi(argv[10]), atoi(argv[9]));
  y.lookup(atoi(argv[9]));
  bool z = y.top();
  for (int i = 1; i <= 13; i++)
    cout << argv[i] << " ";
  cout << y.nodes << " " << y.tests << " " << y.maxv << " " << y.over << " "
       << z << endl;
  return z;
}
