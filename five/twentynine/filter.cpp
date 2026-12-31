// Apply shared signs and endpoint projections to a single family.
// Never join separated angular regions. Kept subintervals are closed.
#define main sweep_main
#include "fast.cpp"
#undef main
#include "endpoints.hpp"

struct Filter : Bank {
  Model M;
  int radius;
  I lim;
  I rows = 0, open = 0, calls = 0;
  Filter(int j, int d, int i, int r, int scale)
      : M(j, d, i), radius(r), lim(F / scale) {
    ck(4 <= scale && scale <= 1024 && r >= 4 && r <= 24 && i >= 0 &&
       M.forms.size() == 1);
  }
  void scan(const Domain &q) {
    ++rows;
    const Region &V = q.v;
    I G = q.G;
    Bands left;
    unique_ptr<Endpoints> ep;
    if (M.J <= 14 && M.d >= 8) {
      Gap &g = get(V, radius);
      g.set(V);
      g.maxsteps = 3000;
      I lo = (M.J + 1) * F;
      for (I z = N / 2; z >= lo; z -= F / 2) {
        if (z >= G)
          continue;
        if (g.trial(z, 0))
          break;
        G = z;
      }
      if (G <= N / 2) {
        Center c;
        c.global(G, M.J, M.d);
        if (!c.possible())
          return;
        ep = make_unique<Endpoints>(g, M);
        ep->init(V, G, c);
      }
    }
    auto check = [&](auto &&self, Arc t) -> void {
      ++calls;
      if (!contactSides(M.forms.front(), V, t) || !M.normals(V, t))
        return;
      if (ep && t.width() <= F / 2 && !ep->trial(t))
        return;
      if (t.width() > lim) {
        self(self, {t.l, t.mid()});
        self(self, {t.mid(), t.r});
      } else if (!left.empty() && left.back().r == t.l)
        left.back().r = t.r;
      else
        left.push_back(t);
    };
    for (auto t : q.t)
      check(check, t);
    if (!left.empty()) {
      ++open;
      Sweep::output(V, G, left);
    }
  }
};
int main(int argc, char **argv) {
  if (argc == 2 && string(argv[1]) == "forms")
    return sweep_main(argc, argv);
  ck(argc == 12 && string(argv[11]) == "resume");
  int j = stoi(argv[1]), d = stoi(argv[2]), idx = stoi(argv[8]);
  Filter a(j, d, idx, stoi(argv[4]), stoi(argv[3]));
  string line;
  while (getline(cin, line)) {
    Domain q;
    q.read(line);
    a.scan(q);
  }
  ck(a.rows > 0);
  cout << "scan " << j << " " << d << " idx " << idx << " forms "
       << a.M.forms.size() << " jobs " << a.rows << " domains " << a.rows
       << " trials " << a.calls << " nodes 0 probes 0 over 0 open " << a.open
       << " cpu " << Sweep::cpu() << endl;
  return a.open ? 1 : 0;
}
