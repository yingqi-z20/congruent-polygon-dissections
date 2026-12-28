#include "orbit.hpp"
#include "corner.hpp"
#include "tilt.hpp"
struct Domain {
    Region v;
    Bands t;
    I G = N;
    void read(const string &line) {
        istringstream in(line);
        string s;
        int dim;
        ck(bool(in >> s >> dim >> G) && s == "open" && G > 0 && G <= N);
        while (in >> s && s != "T") {
            I x = stoll(s), y, z;
            ck(bool(in >> y >> z) && x >= 0 && x <= y && z > 0 && Z(x) + y <= Z(13) * z);
            v.v.push_back({x, y, z});
        }
        ck(s == "T" && v.dim() == dim && !v.v.empty());
        I x, y;
        while (in >> x) {
            ck(bool(in >> y) && 0 <= x && x < y && y <= N);
            t.push_back({x, y});
        }
        ck(in.eof() && !t.empty());
    }
};
struct Sweep : Bank {
    Model M;
    Limits L;
    Bank zero;
    int R = 3, res = 0, budget = 200, filter = 6;
    I lim = F / 16, cap = 40;
    int verbose = 0;
    bool seed = false;
    I domains = 0, trials = 0, calls = 0, open = 0, over = 0, probes = 0;
    Sweep(int j, int d, int i) : M(j, d, i) {}
    static double cpu() { return double(clock()) / CLOCKS_PER_SEC; }
    static void output(const Region &V, I G, const Bands &B) {
        cout << "open " << V.dim() << " " << G;
        for (auto p : V.v)
            cout << " " << p.x << " " << p.y << " " << p.h;
        cout << " T";
        for (auto b : B)
            cout << " " << b.l << " " << b.r;
        cout << endl;
    }
    void scan(const Region &V, I G, const Bands &B, int dep = 0) {
        ck(dep < 400);
        ++domains;
        auto a = V.bounds(1, 0), b = V.bounds(0, 1), D = V.bounds(1, 1);
        I ws = max(a.width(), b.width());
        if (verbose > 1 && domains % 1000 == 0)
            cerr << "step " << domains << " trials " << trials << " open " << open << " a " << steps(a.mid())
                 << " b " << steps(b.mid()) << " cpu " << cpu() << endl;
        if ((!M.e && b.r <= F) || b.l >= (12 - M.e) * F || D.r * 3 < 2 * F)
            return;
        I q = (M.J + 1) * F;
        G = min(G, upperG(V));
        if (G < q)
            return;
        auto cut = [&](Ray z, const Bands &bands) {
            V.divide(z, [&](const Region &U, int) { scan(U, G, bands, dep + 1); });
        };
        auto halve = [&]() { return a.width() >= b.width() ? Ray{F, 0, -a.mid()} : Ray{0, F, -b.mid()}; };
        for (auto z : vector<Ray>{{3, 3, -2},
                                  {0, 1, M.e ? -11 : -12},
                                  {0, 1, -1},
                                  {0, 2, -13},
                                  {1, 0, -1},
                                  {1, 1, -2},
                                  {0, 1, -M.J - 1}}) {
            if (V.split(z)) {
                cut(z, B);
                return;
            }
        }
        if (!M.J && ws <= F / 32 && a.l >= F - F / 16 && a.r <= F && b.l >= 5 * F - F / 16 &&
            b.r <= 5 * F + F / 16)
            for (auto z : vector<Ray>{{0, 1, -5}, {2, -1, 3}, {-1, 1, -4}})
                if (V.split(z)) {
                    cut(z, B);
                    return;
                }
        Ray offer;
        for (int r : {3, filter}) {
            auto &g = get(V, r);
            g.set(V);
            g.maxsteps = r == 3 ? 160 : 850;
            for (int j : {M.J, M.e}) {
                if (!g.trial((j + 1) * F, j ? 0 : F))
                    return;
                int h = g.suggestion();
                if (h >= 0 && !offer)
                    offer = g.cuts[h];
                if (M.e == M.J)
                    break;
            }
            if (r == 3 && ws > F / 3 && offer) {
                cut(offer, B);
                return;
            }
        }
        if (offer && ws > F / 7) {
            cut(offer, B);
            return;
        }
        if (ws > F / 5) {
            cut(halve(), B);
            return;
        }
        if (seed) {
            ++open;
            output(V, G, B);
            return;
        }
        Gap &gg = get(V, filter);
        gg.maxsteps = 600;
        for (I x : {7 * F, 6 * F, 5 * F, 4 * F, 7 * F / 2, 3 * F, 5 * F / 2, 2 * F, 3 * F / 2}) {
            if (x >= G || x <= q)
                continue;
            if (!gg.trial(x, 0))
                G = x;
            else
                break;
        }
        if (!L.refine(gg, M, G, V))
            return;
        int r = ws > F / 12 ? min(2, R) : ws > F / 40 ? min(3, R) : R;
        Gap &g = get(V, r);
        g.set(V);
        Search h(r, g);
        Cover sub(M, V, h);
        unique_ptr<Zero> corner;
        if (M.J == 0 && ws <= F / 12) {
            corner = make_unique<Zero>(zero.get(V, ws <= F / 50 ? max(11, filter) : 7));
            if (!corner->init(V, G, L.c))
                return;
        }
        Bands next;
        I stop = max(lim, ws);
        auto check = [&](auto &&self, Arc t) -> void {
            if (!M.normals(V, t))
                return;
            if (!M.J && Tilt::applies(V, t, G))
                return;
            if (corner && t.width() <= F / 2 && !corner->pass(t))
                return;
            bool leaf = ws <= lim && t.width() <= stop;
            if (t.width() <= F / 2) {
                sub.cap = leaf ? cap : max(I(5), cap / 4);
                sub.budget = leaf ? budget : max(50, budget / 3);
                bool pass = sub.run(t, G, leaf ? res : min(res, 4), L.c);
                ++trials;
                calls += sub.used;
                over += sub.hit;
                if (!pass)
                    return;
                if (leaf && verbose)
                    cerr << fixed << setprecision(8) << "cell " << steps(a.mid()) << " " << steps(b.mid())
                         << " t " << steps(t.mid()) << " G " << steps(G) << " h " << int(sub.hit) << " c "
                         << sub.candidate[0] << " v " << sub.candidate[1] << " " << sub.candidate[2]
                         << " calls " << sub.used << "\n";
            }
            if (t.width() > stop) {
                self(self, {t.l, t.mid()});
                self(self, {t.mid(), t.r});
            } else {
                if (!next.empty() && next.back().r == t.l)
                    next.back().r = t.r;
                else
                    next.push_back(t);
            }
        };
        for (Arc t : B)
            check(check, t);
        probes += h.attempts;
        if (next.empty())
            return;
        if (ws <= lim) {
            open++;
            output(V, G, next);
            return;
        }
        cut(offer ? offer : halve(), next);
    }
};
int main(int argc, char **argv) {
    if (argc == 2 && string(argv[1]) == "forms") {
        for (int j = 0; j <= 9; j++)
            for (int d = 1; d <= 5; d++) {
                int k = 0;
                for (auto p : chains(j, d)) {
                    cout << j << " " << d << " " << k++ << " " << p.ell;
                    for (int g : p.B)
                        cout << " " << p.ell + g;
                    cout << " Y";
                    for (int u : p.A)
                        cout << " " << u;
                    cout << endl;
                }
            }
        return 0;
    }
    if (argc == 2 && string(argv[1]) == "tilt") {
        Tilt v;
        cout << "tilt cells " << v.cases << " peak " << v.maxvisits << endl;
        return 0;
    }
    ck(argc >= 4);
    int j = stoi(argv[1]), d = stoi(argv[2]), idx = argc >= 9 ? stoi(argv[8]) : -1;
    Sweep v(j, d, idx);
    v.seed = string(argv[3]) == "seed";
    I n = v.seed ? 5 : stoll(argv[3]);
    ck(n >= 4 && n <= F / 4);
    v.lim = F / n;
    if (argc >= 5)
        v.R = stoi(argv[4]);
    if (argc >= 6)
        v.res = stoi(argv[5]);
    if (argc >= 7)
        v.cap = stoll(argv[6]);
    if (argc >= 8)
        v.budget = stoi(argv[7]);
    if (argc >= 10)
        v.verbose = stoi(argv[9]);
    if (argc >= 11)
        v.filter = stoi(argv[10]);
    ck(v.R >= 1 && v.R <= 24 && v.filter >= 3 && v.filter <= 24 && v.res >= 0 && v.res <= DEN && v.cap > 0 &&
       v.budget > 0);
    int count = 0;
    if (argc >= 12) {
        ck(argc == 12 && string(argv[11]) == "resume");
        string line;
        while (getline(cin, line)) {
            Domain q;
            q.read(line);
            v.scan(q.v, q.G, q.t);
            count++;
        }
        ck(count > 0);
    } else {
        v.scan(Region::start(), N, {{0, N}});
        count = 1;
    }
    cout << "scan " << j << " " << d << " idx " << idx << " forms " << v.M.forms.size() << " jobs " << count
         << " domains " << v.domains << " trials " << v.trials << " nodes " << v.calls << " probes "
         << v.probes << " over " << v.over << " open " << v.open << " cpu " << Sweep::cpu() << endl;
    return v.open ? 1 : 0;
}
