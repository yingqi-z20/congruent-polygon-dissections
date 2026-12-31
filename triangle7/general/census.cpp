// Orientation census for congruent 7-dissections of the equilateral triangle.
//
// Enumerates 7-multisets of the dihedral group D_m (order 2m) that contain the
// identity and both chiralities, and keeps those passing the first-order
// necessary conditions of README.md, section 4:
//   (N1) D(1)=0, or D(1) is divisible by 7^delta;
//   (N2) the Hadwiger system is solvable at every singular frequency;
//   (N3) the corank mod 7 of the regular matrix is at least rankNeed;
//   (N4) two placements differ by a non-trivial symmetry of T;
// and whose linear parts generate D_m.
//
// No candidate is discarded on the strength of a floating-point comparison
// alone.  A frequency determinant Delta_j with |Delta_j| < EPS is declared
// zero only after it vanishes modulo NP primes p = 1 (mod m), p > 2^60, at
// the degree-one prime given by xi -> g_p.  If Delta_j were nonzero, its norm
// from Q(xi_m) would be divisible by all these primes, while
//     |N(Delta_j)| <= Delta_j^2 * 36^(phi(m)-2) < 2^(60 NP)
// by the choice of NP; so the test is exact in both directions.  The same
// argument decides A_j = 0.  Decisions "nonzero" taken from doubles concern
// quantities bounded below by EPS with rounding errors below 1e-12.
// census_post.py repeats every test on the survivors with exact integer
// arithmetic.  The 7-adic valuation of D(1) is computed from the Galois-orbit
// norms of the frequency determinants, each reconstructed from two primes.
//
// Only the frequencies 1 <= j <= m/2 are evaluated: Delta_{m-j} = Delta_j and
// the conditions at m-j are the complex conjugates of those at j.
//
// Element index e in [0,2m): e<m is the rotation xi^e, e>=m is the
// reflection x -> xi^(e-m) conj(x).
//
// usage: census m type [part nparts]
//   type = med  : conjugation is a median reflection of T
//          tilt : no reflection of D_m preserves the edge directions of T
//          edge : m odd, conjugation maps T to -T
#include <cmath>
#include <complex>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <string>
#include <vector>

using cd = std::complex<double>;
using u64 = uint64_t;
using u128 = unsigned __int128;
using i128 = __int128;

static int m;
static std::string type;
static std::vector<cd> root;
static std::vector<char> target;
static std::vector<int> orbitOf;      // orbit index of frequency j (by gcd)
static int norbits;
static bool allowNonsingular;
static int delta;
static const double EPS = 1e-7;
static long long total = 0, keptS = 0, keptN = 0, big = 0, dropRank = 0, dropPartner = 0, dropGen = 0, tinyNonzero = 0;
static int pick[7];
static bool checkMatrix = false;
static int typeCode = 0;           // 0 med, 1 tilt, 2 edge
static int rankNeed;                  // weakest incidence bound for the type
static int phiM;

static inline int mulG(int a, int b) {
    // a,b in [0,2m): rotation xi^e or reflection xi^(e-m) conj
    bool ra = a >= m, rb = b >= m;
    int ka = ra ? a - m : a, kb = rb ? b - m : b;
    int k = ra ? (ka - kb + m) % m : (ka + kb) % m;
    return (ra != rb) ? k + m : k;
}
static inline int invG(int a) { return a >= m ? a : (m - a) % m; }

// ---- corank over F_7 of the regular-representation matrix of sum a_i ----
// Right multiplication by sum a_i on F_7[D_m] is the 2x2 matrix
//     N = [[a(x), b(x)], [b(1/x), a(1/x)]]   over  F_7[x]/(x^m-1),
// a, b the exponent polynomials of the rotations / reflections.  Lifting N to
// F_7[x] with invariant factors d1 | d2 (d1 = gcd of the entries, d1 d2 = det),
// the kernel has dimension deg gcd(d1, x^m-1) + deg gcd(d2, x^m-1).
// corank7_matrix() is the direct Gaussian elimination, kept for cross-checks.
using Poly = std::vector<int>;          // coefficients mod 7, no trailing zeros
static const int INV7[7] = {0, 1, 4, 5, 2, 3, 6};
static void trim(Poly &p) { while (!p.empty() && p.back() == 0) p.pop_back(); }
static Poly polyMod(Poly a, const Poly &b) {       // b nonzero
    int db = (int)b.size() - 1, iv = INV7[b[db]];
    while ((int)a.size() - 1 >= db) {
        int c = a.back() * iv % 7;
        if (c) {
            int sh = (int)a.size() - 1 - db;
            for (int k = 0; k <= db; ++k) a[sh + k] = (a[sh + k] + (7 - c) * b[k]) % 7;
        }
        a.pop_back();
        trim(a);
    }
    return a;
}
static Poly polyGcd(Poly a, Poly b) {
    trim(a); trim(b);
    while (!b.empty()) { Poly r = polyMod(a, b); a.swap(b); b.swap(r); }
    return a;
}
static Poly polyDivExact(Poly a, const Poly &b) {  // a divisible by b
    Poly q;
    if (a.empty()) return q;
    int db = (int)b.size() - 1, iv = INV7[b[db]];
    q.assign(a.size() - db, 0);
    for (int i = (int)a.size() - 1 - db; i >= 0; --i) {
        int c = a[i + db] * iv % 7;
        q[i] = c;
        if (c) for (int k = 0; k <= db; ++k) a[i + k] = (a[i + k] + (7 - c) * b[k]) % 7;
    }
    trim(q);
    return q;
}
static int corank7() {
    Poly a(m, 0), b(m, 0), ar(m, 0), br(m, 0);
    for (int i = 0; i < 7; ++i) {
        int e = pick[i], k = e < m ? e : e - m;
        Poly &p = e < m ? a : b, &pr = e < m ? ar : br;
        p[k] = (p[k] + 1) % 7;
        pr[(m - k) % m] = (pr[(m - k) % m] + 1) % 7;
    }
    Poly f(m + 1, 0);
    f[0] = 6; f[m] = 1;
    Poly det(2 * m, 0);
    for (int i = 0; i < m; ++i) {
        if (a[i]) for (int j = 0; j < m; ++j) det[i + j] = (det[i + j] + a[i] * ar[j]) % 7;
        if (b[i]) for (int j = 0; j < m; ++j) det[i + j] = (det[i + j] + (7 - b[i]) * br[j]) % 7;
    }
    trim(det);
    Poly d1 = polyGcd(polyGcd(a, b), polyGcd(ar, br));   // nonzero: the identity is a rotation
    int s = (int)polyGcd(d1, f).size() - 1;
    if (det.empty()) return s + m;
    Poly d2 = polyDivExact(det, d1);
    return s + (int)polyGcd(d2, f).size() - 1;
}
static int corank7_matrix() {
    int n = 2 * m;
    static std::vector<int> M;
    M.assign((size_t)n * n, 0);
    for (int h = 0; h < n; ++h)
        for (int i = 0; i < 7; ++i) M[(size_t)h * n + mulG(h, pick[i])] += 1;
    for (auto &x : M) x %= 7;
    int rank = 0;
    for (int c = 0; c < n && rank < n; ++c) {
        int p = -1;
        for (int r = rank; r < n; ++r) if (M[(size_t)r * n + c]) { p = r; break; }
        if (p < 0) continue;
        if (p != rank) for (int k = 0; k < n; ++k) std::swap(M[(size_t)p * n + k], M[(size_t)rank * n + k]);
        int iv = INV7[M[(size_t)rank * n + c]];
        for (int k = c; k < n; ++k) M[(size_t)rank * n + k] = M[(size_t)rank * n + k] * iv % 7;
        for (int r = 0; r < n; ++r) if (r != rank) {
            int fct = M[(size_t)r * n + c];
            if (!fct) continue;
            for (int k = c; k < n; ++k) M[(size_t)r * n + k] = (M[(size_t)r * n + k] + (7 - fct) * M[(size_t)rank * n + k]) % 7;
        }
        ++rank;
    }
    return n - rank;
}

// partner condition: a_i' a_i^{-1} in C_+ \ {1} for some i != i'
static bool hasPartner() {
    bool has3 = m % 3 == 0;
    for (int i = 0; i < 7; ++i) for (int j = 0; j < 7; ++j) if (i != j) {
        int q = mulG(pick[i], invG(pick[j]));
        if (q == 0) continue;
        if (q < m) { if (has3 && q % (m / 3) == 0) return true; }
        else if (type == "med") { int k = q - m; if (k == 0 || (has3 && k % (m / 3) == 0)) return true; }
    }
    return false;
}

// the linear parts generate the whole of D_m
static bool generates() {
    int g = m;
    bool refl = false;
    int firstRefl = -1;
    for (int i = 0; i < 7; ++i) {
        int e = pick[i];
        if (e < m) g = std::gcd(g, e);
        else { if (firstRefl < 0) firstRefl = e - m; else g = std::gcd(g, ((e - m) - firstRefl + m) % m); refl = true; }
    }
    return refl && g == 1;
}

static const int MAXP = 12;
static int NP = 2;                    // number of primes used by the exact zero tests
static u64 P[MAXP];
static std::vector<u64> rootP[MAXP];
static int J;                         // largest frequency evaluated, floor(m/2)

static u64 mulmod(u64 a, u64 b, u64 p) { return (u128)a * b % p; }
static u64 powmod(u64 a, u64 e, u64 p) {
    u64 r = 1;
    for (; e; e >>= 1, a = mulmod(a, a, p)) if (e & 1) r = mulmod(r, a, p);
    return r;
}
static bool isPrime(u64 n) {
    if (n < 2) return false;
    for (u64 q : {2ull, 3ull, 5ull, 7ull, 11ull, 13ull, 17ull, 19ull, 23ull, 29ull, 31ull, 37ull}) {
        if (n % q == 0) return n == q;
    }
    u64 d = n - 1; int s = 0;
    while (d % 2 == 0) { d /= 2; ++s; }
    for (u64 a : {2ull, 3ull, 5ull, 7ull, 11ull, 13ull, 17ull, 19ull, 23ull, 29ull, 31ull, 37ull}) {
        u64 x = powmod(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool comp = true;
        for (int i = 1; i < s; ++i) { x = mulmod(x, x, n); if (x == n - 1) { comp = false; break; } }
        if (comp) return false;
    }
    return true;
}
static void setupPrimes() {
    u64 base = (1ull << 61) / m * m + 1;
    int found = 0;
    for (u64 p = base; found < NP; p -= m) {
        if (p <= (1ull << 60)) { std::fprintf(stderr, "prime search left the range\n"); std::abort(); }
        if (!isPrime(p)) continue;
        // primitive m-th root of unity
        u64 g = 0;
        for (u64 h = 2;; ++h) {
            g = powmod(h, (p - 1) / m, p);
            bool ok = true;
            int mm = m;
            for (int q = 2; q <= mm; ++q) if (mm % q == 0) {
                if (powmod(g, m / q, p) == 1) ok = false;
                while (mm % q == 0) mm /= q;
            }
            if (ok) break;
        }
        P[found] = p;
        rootP[found].resize(m);
        u64 x = 1;
        for (int t = 0; t < m; ++t) { rootP[found][t] = x; x = mulmod(x, g, p); }
        ++found;
    }
}

struct Level { std::vector<cd> A, B; };
static Level lev[8];

// exact tests, see the header comment; called only when the double is below EPS
static bool exactDeltaZero(int j) {
    for (int s = 0; s < NP; ++s) {
        u64 p = P[s], a = 0, an = 0, b = 0, bn = 0;
        for (int i = 0; i < 7; ++i) {
            int e = pick[i], k = e < m ? e : e - m;
            int idx = (int)((long long)j * k % m);
            u64 r = rootP[s][idx], rn = rootP[s][idx ? m - idx : 0];
            if (e < m) { a += r; if (a >= p) a -= p; an += rn; if (an >= p) an -= p; }
            else { b += r; if (b >= p) b -= p; bn += rn; if (bn >= p) bn -= p; }
        }
        if ((mulmod(a, an, p) + p - mulmod(b, bn, p)) % p) return false;
    }
    return true;
}
static bool exactAZero(int j) {
    for (int s = 0; s < NP; ++s) {
        u64 p = P[s], a = 0;
        for (int i = 0; i < 7; ++i) {
            int e = pick[i];
            if (e >= m) continue;
            a += rootP[s][(int)((long long)j * e % m)];
            if (a >= p) a -= p;
        }
        if (a) return false;
    }
    return true;
}
static int exactStatus[64];           // per Galois orbit of frequencies: -1 unknown, 0 nonzero, 1 zero

// exact 7-adic valuation of D(1); returns -1 when an orbit norm may exceed the CRT range
static int valuation7(int nd, int nr) {
    std::vector<u64> prod[2];
    for (int s = 0; s < 2; ++s) {
        u64 p = P[s];
        std::vector<u64> A(m, 0), B(m, 0);
        for (int i = 0; i < 7; ++i) {
            int e = pick[i], k = e < m ? e : e - m;
            std::vector<u64> &V = e < m ? A : B;
            for (int j = 0; j < m; ++j) { V[j] += rootP[s][(long long)j * k % m]; if (V[j] >= p) V[j] -= p; }
        }
        prod[s].assign(norbits, 1);
        for (int j = 1; j < m; ++j) {
            u64 d = (mulmod(A[j], A[m - j], p) + p - mulmod(B[j], B[m - j], p)) % p;
            prod[s][orbitOf[j]] = mulmod(prod[s][orbitOf[j]], d, p);
        }
    }
    int a = nd * nd - nr * nr;
    if (a < 0) a = -a;
    int v = 0;
    while (a % 7 == 0) { a /= 7; ++v; }
    u64 inv = powmod(P[0] % P[1], P[1] - 2, P[1]);
    for (int o = 0; o < norbits; ++o) {
        u64 r0 = prod[0][o], r1 = prod[1][o];
        u64 t = mulmod((r1 + P[1] - r0 % P[1]) % P[1], inv, P[1]);
        u128 x = (u128)r0 + (u128)P[0] * t;          // in [0, P0*P1)
        u128 M = (u128)P[0] * P[1];
        i128 val = x > M / 2 ? -(i128)(M - x) : (i128)x;
        if (val == 0) return -2;                     // should not happen: caller saw no zero
        if (val < 0) val = -val;
        while (val % 7 == 0) { val /= 7; ++v; }
    }
    return v;
}

static void leaf(int nd, int nr) {
    ++total;
    if (nr == 0) return;
    const std::vector<cd> &A = lev[6].A, &B = lev[6].B;
    bool singular = false;
    for (int o = 0; o < norbits; ++o) exactStatus[o] = -1;
    for (int j = 1; j <= J; ++j) {
        double a2 = std::norm(A[j]), b2 = std::norm(B[j]);
        double d = a2 - b2;
        if (std::fabs(d) < EPS) {
            int o = orbitOf[j];
            if (exactStatus[o] < 0) exactStatus[o] = exactDeltaZero(j) ? 1 : 0;
            if (!exactStatus[o]) { ++tinyNonzero; continue; }
            singular = true;
            if (target[j]) {
                if (typeCode == 1) return;
                if (a2 < EPS && exactAZero(j)) return;
                cd diff = (typeCode == 0) ? A[j] - std::conj(B[j]) : A[j] + std::conj(B[j]);
                if (std::norm(diff) > EPS) return;
            }
        }
    }
    int v = -9;
    if (!singular) {
        if (!allowNonsingular) return;
        // size bound, then the exact valuation of D(1); logarithms are upper bounds
        std::vector<double> lg(norbits, 0.0);
        double sumlog = std::log2(std::fabs((double)(nd * nd - nr * nr)));
        for (int j = 1; j <= J; ++j) {
            double dd = std::fabs(std::norm(A[j]) - std::norm(B[j]));
            double l = (2 * j == m ? 1.0 : 2.0) * std::log2(dd < EPS ? EPS : dd);
            lg[orbitOf[j]] += l;
            sumlog += l;
        }
        if (sumlog < delta * std::log2(7.0) - 1e-6) return;
        for (int o = 0; o < norbits; ++o) if (lg[o] > 118) { ++big; v = -1; }
        if (v != -1) {
            v = valuation7(nd, nr);
            if (v >= 0 && v < delta) return;
        }
    }
    if (!generates()) { ++dropGen; return; }
    if (!hasPartner()) { ++dropPartner; return; }
    int s7 = corank7();
    if (checkMatrix && s7 != corank7_matrix()) { std::fprintf(stderr, "CORANK MISMATCH\n"); std::abort(); }
    if (s7 < rankNeed) { ++dropRank; return; }
    if (singular) ++keptS; else ++keptN;
    std::printf("%d %s %c %d %d", m, type.c_str(), singular ? 'S' : 'N', v, s7);
    for (int i = 0; i < 7; ++i) std::printf(" %d", pick[i]);
    std::printf("\n");
}

static void rec(int depth, int start, int nd, int nr) {
    if (depth == 6) { leaf(nd, nr); return; }
    const Level &cur = lev[depth];
    Level &nxt = lev[depth + 1];
    for (int e = start; e < 2 * m; ++e) {
        pick[depth + 1] = e;
        int k = e < m ? e : e - m;
        if (e < m) {
            for (int j = 0; j <= J; ++j) { nxt.A[j] = cur.A[j] + root[(long long)j * k % m]; nxt.B[j] = cur.B[j]; }
            rec(depth + 1, e, nd + 1, nr);
        } else {
            for (int j = 0; j <= J; ++j) { nxt.A[j] = cur.A[j]; nxt.B[j] = cur.B[j] + root[(long long)j * k % m]; }
            rec(depth + 1, e, nd, nr + 1);
        }
    }
}

int main(int argc, char **argv) {
    if (argc < 3) { std::fprintf(stderr, "usage: census m type [part nparts]\n"); return 2; }
    m = std::atoi(argv[1]);
    type = argv[2];
    int part = argc > 4 ? std::atoi(argv[3]) : 0, nparts = argc > 4 ? std::atoi(argv[4]) : 1;
    bool has3 = m % 3 == 0, even = m % 2 == 0;
    if (type != "med" && type != "tilt" && type != "edge") return 2;
    if (type == "edge" && (even || !has3)) return 2;
    typeCode = type == "med" ? 0 : (type == "tilt" ? 1 : 2);
    root.resize(m);
    for (int t = 0; t < m; ++t) root[t] = std::polar(1.0, 2 * M_PI * t / m);
    target.assign(m, 0);
    for (int j = 0; j < m; ++j) {
        int c;
        if (type == "edge") c = (j % 3 == 0) ? 3 : 0;
        else {
            int base = has3 ? ((j % 3 == 0) ? 3 : 0) : 1;
            int sign = even ? ((j % 2 == 0) ? 0 : 2) : 1;
            c = base * sign;
        }
        target[j] = c != 0;
    }
    if (type == "med") { allowNonsingular = even; delta = m / 2; }
    else if (type == "tilt") { allowNonsingular = even; delta = m; }
    else { allowNonsingular = true; delta = m; }
    // Galois orbits of nonzero frequencies are the classes of gcd(j,m)
    orbitOf.assign(m, -1);
    norbits = 0;
    {
        std::vector<int> id(m + 1, -1);
        for (int j = 1; j < m; ++j) {
            int g = std::gcd(j, m);
            if (id[g] < 0) id[g] = norbits++;
            orbitOf[j] = id[g];
        }
    }
    phiM = 0;
    for (int t = 1; t <= m; ++t) if (std::gcd(t, m) == 1) ++phiM;
    // weakest form of the incidence bound (README.md, section 4, N3)
    if (!has3) rankNeed = phiM;
    else if (type == "edge" || even) rankNeed = phiM / 2;
    else rankNeed = phiM;
    J = m / 2;
    if (norbits > 64) return 2;
    {   // number of primes that makes the exact zero tests rigorous (header comment)
        double needBits = std::log2(36.0) * (phiM - 2) + 2 * std::log2(1e-6) + 2;
        NP = 2;
        while (60.0 * NP <= needBits) ++NP;
        if (NP > MAXP) { std::fprintf(stderr, "too many primes needed\n"); return 2; }
    }
    setupPrimes();
    checkMatrix = std::getenv("T7_CHECK") != nullptr;
    for (int d = 0; d < 8; ++d) { lev[d].A.assign(m, cd(0)); lev[d].B.assign(m, cd(0)); }
    for (int j = 0; j < m; ++j) lev[0].A[j] = 1.0;
    pick[0] = 0;
    const Level &cur = lev[0];
    Level &nxt = lev[1];
    for (int e = 0; e < 2 * m; ++e) {
        if (e % nparts != part) continue;
        pick[1] = e;
        int k = e < m ? e : e - m;
        if (e < m) {
            for (int j = 0; j <= J; ++j) { nxt.A[j] = cur.A[j] + root[(long long)j * k % m]; nxt.B[j] = cur.B[j]; }
            rec(1, e, 2, 0);
        } else {
            for (int j = 0; j <= J; ++j) { nxt.A[j] = cur.A[j]; nxt.B[j] = cur.B[j] + root[(long long)j * k % m]; }
            rec(1, e, 1, 1);
        }
    }
    std::fprintf(stderr, "m=%d type=%s part=%d/%d total=%lld singular=%lld nonsingular=%lld big=%lld dropGen=%lld dropPartner=%lld dropRank=%lld tinyNonzero=%lld\n",
                 m, type.c_str(), part, nparts, total, keptS, keptN, big, dropGen, dropPartner, dropRank, tinyNonzero);
    return 0;
}
