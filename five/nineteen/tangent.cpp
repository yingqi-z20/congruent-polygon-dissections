#include "penta.hpp"
using namespace Tangent;
using Cuts = vector<Forms>;
struct Site {
    bool ok = true;
    Cuts cuts;
    void add(Forms f) {
        bound(f);
        cuts.push_back(f);
    }
};
inline I cs(int u) { return co(u * D2) / (U / K); }
inline I ss(int u) { return sn(u * D2) / (U / K); }
// C=c/x, Y=Im(v)/x, (A,B,T)=K*kappa*(alpha,beta,tau)/x, x=Re(v).
struct Case : Logic {
    int J, aa, bb, twice, den, dt;
    vector<vector<Site>> tab;
    Case(int r, int j, int a, int b, int t, int n, int m)
        : Logic(r, {}), J(j), aa(a), bb(b), twice(t), den(n), dt(m) {
        ck((j == 0 || j == 1) && (t - j) % 2 == 0 && r >= 2 && r <= 8 && n == 2048 &&
           (m == 1024 || m == 2048));
        maxsteps = 3000;
        for (auto &form : chains(j, 8))
            ck(form.B.size() == 9);
        for (int g : {-j, -8, 8, -6, 6, -4, 4, -2, 2, 0}) {
            bool x = tab.size() > 0;
            auto &v = tab.emplace_back(cn);
            for (int u = 0; u < cn; u++)
                init_site(v[u], g, x, u);
        }
    }
    // Source x with nominal angle g/2. Image to y with a shift r/2 and
    // angular deviation ia+jb+kt, with conjugation e=-1.
    void image(Site &out, int g, bool x, int e, bool y, int r, int i, int j, int k) {
        I h = (abs(i) + abs(j)) * I(dt) + abs(k) * I(den);
        I cnt = I(den) * dt;
        ck(25 * h <= cnt);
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
            f[X] -= 12 + divceil(3 * K * h, cnt);
            out.add(f);
        }
    }
    void init_site(Site &s, int g, bool x, int u) {
        for (int q : cols[u]) {
            auto [i, j] = xy[q / 2];
            int w = 2 * (i * aa - j * bb);
            image(s, g, x, 1, false, w + (x ? twice : 0), i, -j, x);
            if (!x) {
                int k = mod(w / 2 + 9, 19) - 9;
                if (!k) {
                    if ((i - j) % 6) {
                        s.ok = false;
                        return;
                    }
                    s.add({0, 0, i, -j, 0, 0});
                    s.add({0, 0, -i, j, 0, 0});
                }
                if (J == 1 && k == 1) {
                    s.ok = false;
                    return;
                }
                if ((!J && abs(k) == 1) || (J == 1 && k == 2))
                    s.add({0, 0, -i * k, j * k, 0, 0});
            }
        }
        int e = u % 2 ? -1 : 1;
        auto [i, j] = xy[u / 2];
        int w = e * 2 * (i * aa - j * bb);
        int l = x ? (e - 1) : -1;
        if (!x) {
            int k = mod(w + e * g - twice + 19, 38) - 19;
            if (abs(k) < 8) {
                s.ok = false;
                return;
            }
            if (abs(k) == 8) {
                int z = k / 8;
                s.add({0, 0, -z * e * i, z * e * j, z, 0});
            }
        }
        image(s, g, x, e, true, w + l * twice, e * i, -e * j, l);
    }
    vector<Site> *src = nullptr;
    Coords ctr;
    const Body *dom;
    Cuts why;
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
        if (m == 64 * W0)
            return true;
        if (dom->possible(p) && find(why.begin(), why.end(), p) == why.end())
            why.push_back(p);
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
        if (s && (!valid(0) || !occupy(0)))
            return false;
        return dfs(0);
    }
    I nodes = 0, cap = 30000, tests = 0, maxv = 0, over = 0;
    bool pass(Body &b, int dep) {
        if (++nodes > cap || dep >= 300) {
            cerr << "limit " << dep << " planes " << b.p.size() << " maxv " << b.v.size() << endl;
            return true;
        }
        maxv = max(maxv, I(b.v.size()));
        ctr = b.center();
        dom = &b;
        Cuts best;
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
                cerr << " " << double(ctr[k]) / W0 / (k < 2 ? 1 : K);
            cerr << endl;
            return true;
        }
        sort(best.begin(), best.end(),
             [&](const Forms &u, const Forms &v) { return eval(u, ctr) > eval(v, ctr); });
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
    // A=1 additionally assumes a>1 and b=7a.
    bool top() {
        Body b;
        if (aa == 1) {
            ck(bb == 7);
            if (!b.clip({0, 0, 7, -1, 0, 0}) || !b.clip({0, 0, -7, 1, 0, 0}) || !b.clip({0, 0, -1, 0, 0, 0}))
                return false;
        }
        // f >= cos(4 pi/19), lower bound on both endpoint projections.
        for (int z : {-1, 1})
            if (!b.clip({cs(4), -z * ss(8), 0, 0, 0, -cs(8) - 12}))
                return false;
        for (int s = 1; s < int(tab.size()); s++)
            for (const auto &f : tab[s][0].cuts)
                if (!b.clip(f))
                    return false;
        return pass(b, 0);
    }
};
int main() {
    cout << "J A B 2t radius inv_ab inv_t nodes queries max_vertices budget_hits open" << endl;
    for (auto q : vector<array<int, 6>>{{0, 1, 7, 0, 5, 2048},
                                        {0, 3, 6, 34, 4, 2048},
                                        {0, 3, 6, 36, 5, 2048},
                                        {1, 3, 6, 35, 3, 2048},
                                        {1, 4, 8, 3, 3, 1024},
                                        {1, 7, 8, 19, 3, 2048}}) {
        auto [j, a, b, t, r, m] = q;
        Case y(r, j, a, b, t, 2048, m);
        bool z = y.top();
        cout << j << " " << a << " " << b << " " << t << " " << r << " " << 2048 << " " << m << " " << y.nodes
             << " " << y.tests << " " << y.maxv << " " << y.over << " " << z << endl;
        ck(!z);
    }
}
