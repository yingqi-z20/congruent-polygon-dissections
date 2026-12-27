// 正六边形，三平行四边形模型。证明、范围、编译与复核命令见 prime3.zh.md。
// 本程序只负责列出一个覆盖所有可能解的有理尺寸清单。标准输出交 prime3.py --certify。
// 编译时加 -DNO_INTERVAL 可完全跳过区间加速。两次的原始清单可能大小不同。
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using I = long long;
using L = __int128_t;
using U = uint64_t;
using Row = array<int, 6>;
using Eq = array<I, 7>;
template <class T, size_t K> ostream &operator<<(ostream &o, const array<T, K> &a) {
  o << "(";
  for (int j = 0; j < K; j++)
    o << (j ? "," : "") << a[j];
  return o << ")";
}
#define FOR(j) for (int j = 0; j < 6; j++)
#define ALL(v) begin(v), end(v)
struct Rref {
  int n = 0, bs[6] = {}, mask = 0;
  Eq a[6] = {};
  I det = 1;
  // 主元列为 det 乘单位阵。其他位置是同阶子式带符号的值。
  // 若是增加秩的方程返回 1，已蕴含返回 0；无正解或矛盾返回 -1。
  int append(const Row &row) {
    Eq r{};
    FOR(j) r[j] = row[j] * det;
    r[6] = det;
    for (int i = 0; i < n; i++)
      if (row[bs[i]])
        for (int j = 0; j < 7; j++)
          r[j] -= row[bs[i]] * a[i][j];
    int b = 0;
    while (b < 6 && !r[b])
      b++;
    if (b == 6)
      return r[6] ? -1 : 0;
    I z = abs(r[b]);
    if (r[b] < 0)
      for (auto &v : r)
        v = -v;
    for (int i = 0; i < n; i++) {
      I c = a[i][b];
      for (int j = 0; j < 7; j++)
        a[i][j] = (z * a[i][j] - c * r[j]) / det;
      if (a[i][6] <= 0 || a[i][6] > z) {
        bool impossible = true;
        FOR(j)
        if (j != bs[i] && ((a[i][6] <= 0 && a[i][j] < 0) || (a[i][6] > z && a[i][j] > 0)))
            impossible = false;
        if (impossible)
          return -1;
      }
    }
    bs[n] = b;
    mask |= 1 << b;
    a[n++] = r;
    det = z;
    return 1;
  }
  int classification(const Row &row) const {
    for (int k = 0; k < n; k++)
      if (row[bs[k]]) {
        for (int bit = mask ^ 63; bit; bit &= bit - 1) {
          int j = __builtin_ctz(bit);
          I v = row[j] * det;
          for (int i = k; i < n; i++)
            v -= row[bs[i]] * a[i][j];
          if (v)
            return 1;
        }
        I v = det;
        for (int i = k; i < n; i++)
          v -= row[bs[i]] * a[i][6];
        return v ? -1 : 0;
      }
    return 1;
  }
};
struct RowN {
  Row r;
  int layers;
  U slots;
};
struct Search {
  int p, id, dup, w[3], inv[20] = {};
  Row N[6], res;
  int A[2][3], den[2];
  int area[3];
  U slots = 0;
  vector<RowN> all, rows;
  vector<vector<bool>> ok;
  I calls[8] = {}, found = 0;
  set<Eq> sols;
  chrono::steady_clock::time_point start = chrono::steady_clock::now();
  double sec() { return chrono::duration<double>(chrono::steady_clock::now() - start).count(); }
  int mod(int n) { return (n % p + p) % p; }
  bool init() {
    if (!(cin >> p))
      return false;
    if (!(cin >> id >> dup >> w[0] >> w[1] >> w[2]) ||
        (p != 5 && p != 7 && p != 11 && p != 13 && p != 17 && p != 19))
      throw runtime_error("方向表输入有误");
    for (int i = 1; i < p; i++)
      for (int j = 1; j < p; j++)
        if ((i * j) % p == 1)
          inv[i] = j;
    map<Row, int> freq;
    for (int f = 0; f < 6; f += 2) {
      FOR(i) {
        if (!(cin >> N[f][i]) || N[f][i] < 0 || N[f][i] >= p)
          throw runtime_error("方向计数有误");
        N[f + 1][i ^ 1] = N[f][i];
      }
      if (accumulate(ALL(N[f]), 0) > 2 * p)
        throw runtime_error("矩形数超过上界");
    }
    for (int i = 0; i < 3; i++)
      area[i] = N[0][2 * i] + N[0][2 * i + 1];
    // 三个归一化面积排成的向量位于一条线段。A[b]/den[b] 是两个端点。
    if (dup) {
      int x = area[0], y = area[2];
      assert(x != y);
      for (int b = 0; b < 2; b++) {
        den[b] = abs(x - y) * p;
        A[b][b] = abs(p - 3 * y);
        A[b][1 - b] = 0;
        A[b][2] = abs(3 * x - p);
      }
    } else {
      for (int b = 0; b < 2; b++) {
        int v = b ? *max_element(ALL(w)) : *min_element(ALL(w));
        den[b] = abs(v) * p;
        for (int i = 0; i < 3; i++)
          A[b][i] = abs(v - w[i]);
      }
    }
    FOR(f) {
      FOR(i) if (N[f][i]) { slots |= U(1) << (6 * f + i); }
      Row rr{};
      auto rec = [&](auto &run, int k, int s) -> void {
        if (k == 6) {
          if (s && lower(rr, 1))
            freq[rr] |= 1 << f;
          return;
        }
        for (int j = 0; j <= N[f][k]; j++) {
          rr[k] = j;
          run(run, k + 1, s + j);
        }
      };
      rec(rec, 0, 0);
    }
    for (auto &[r, f] : freq) {
      int mask = 0;
      U sl = 0;
      FOR(i) if (r[i]) mask |= 1 << i;
      FOR(i) if (f >> i & 1) sl |= U(mask) << (6 * i);
      all.push_back({r, f, sl});
    }
    return true;
  }
  // 用算术几何平均不等式得到凹下界，只需检查面积线段的两端。
  // 根号用整数下界。浮点开方只给初值，最终由整数平方校正。
  bool lower(Row r, int h) const {
    for (int b = 0; b < 2; b++) {
      I m = 0;
      for (int i = 0; i < 3; i++) {
        int x = r[2 * i], y = r[2 * i + 1], a = A[b][i];
        if (x * y) {
          I v = I(40000) * x * y * a * den[b];
          int z = (int)sqrt(double(v));
          while (I(z) * z > v)
            z--;
          while (I(z + 1) * (z + 1) <= v)
            z++;
          m += z;
        } else
          m += I(100) * (x + y) * a;
      }
      if (m <= I(100) * den[b] * h)
        return true;
    }
    return false;
  }
  bool pair_ok(const Row &a, const Row &b) {
    bool x = false, y = false;
    Row r;
    FOR(j) {
      x |= a[j] < b[j];
      y |= a[j] > b[j];
      r[j] = a[j] + b[j];
    }
    return x && y && lower(r, 2);
  }
  // 秩为 5 时有一个自由变量。两条面积等式是二次多项式。
  // 有公共根时结式必为零，模任意固定整数仍为零。只剪去不为零者。
  bool check5(const Rref &H) const {
    const I modP = 1000003;
    int t = __builtin_ctz(63 ^ H.mask);
    I a[6] = {}, b[6] = {};
    b[t] = H.det;
    for (int i = 0; i < 5; i++) {
      a[H.bs[i]] = H.a[i][6];
      b[H.bs[i]] = -H.a[i][t];
    }
    I d = H.det % modP;
    I A[3] = {-3 * d * d, 0, 0}, B[3] = {-d * d, 0, 0};
    for (int j = 0; j < 6; j += 2) {
      I c[3] = {a[j] * a[j + 1], a[j] * b[j + 1] + a[j + 1] * b[j], b[j] * b[j + 1]};
      for (int k = 0; k < 3; k++) {
        A[k] += p * (c[k] % modP);
        B[k] += area[j / 2] * (c[k] % modP);
      }
    }
    for (int j = 0; j < 3; j++) {
      A[j] %= modP;
      B[j] %= modP;
    }
    I x = (A[2] * B[0] - B[2] * A[0]) % modP, y = (A[2] * B[1] - B[2] * A[1]) % modP,
      z = (A[1] * B[0] - B[1] * A[0]) % modP;
    return (x * x - y * z) % modP == 0;
  }
  // 秩为 6 时各边长完全确定。用实际整数分子分母验算两个面积方程。
  bool check6(const Rref &H) {
    Eq vals;
    I d = H.det;
    vals[6] = d;
    for (int j = 0; j < 6; j++) {
      I u = H.a[j][6];
      if (u <= 0 || u > d)
        return false;
      vals[H.bs[j]] = u;
    }
    L A = 0, B = 0;
    for (int i = 0; i < 6; i += 2) {
      L t = L(vals[i]) * vals[i + 1];
      A += t;
      B += area[i / 2] * t;
    }
    if (A * p != L(3) * d * d || B != L(d) * d)
      return false;
    I sg = d;
    for (auto x : vals)
      sg = gcd(sg, x);
    for (auto &x : vals)
      x /= sg;
    if (vals[6] % p)
      return false;
    FOR(i) FOR(j) if ((vals[i] * res[j] - vals[j] * res[i]) % p) return false;
    if (sols.insert(vals).second) {
      cout << "solution " << p << "," << id << " " << res << " " << vals << endl;
    }
    found++;
    return true;
  }
  bool modSpan(const vector<int> &T) {
    // 对每族截线，在 F_p 中验证 (N_j r_{j^1},0) 属于 (m,1) 的张成空间。
    FOR(f) {
      int a[7][7] = {};
      for (auto t : T) {
        auto &r = rows[t];
        if (!(r.layers >> f & 1))
          continue;
        int v[7];
        FOR(j) v[j] = r.r[j];
        v[6] = 1;
        for (int j = 0; j <= 6; j++)
          if (v[j]) {
            if (!a[j][j]) {
              for (int i = j; i <= 6; i++)
                a[j][i] = (v[i] * inv[v[j]]) % p;
              break;
            } else {
              for (int i = j + 1; i <= 6; i++)
                v[i] = mod(v[i] - a[j][i] * v[j]);
            }
          }
      }
      int q[7];
      FOR(j) q[j] = (N[f][j] * res[j ^ 1]) % p;
      q[6] = 0;
      for (int j = 0; j <= 6; j++)
        if (q[j]) {
          if (!a[j][j])
            return false;
          for (int i = j + 1; i <= 6; i++)
            q[i] = mod(q[i] - q[j] * a[j][i]);
        }
    }
    return true;
  }

  // 可选的区间加速。变量 0..5 是六边长，6 是两个面积端点之间的参数。
  // 边界统一乘 Q，向外舍入。Q 只影响剪枝力度，不限制边长分母。
  static constexpr int Q = 8192;
  struct Box {
    int l[7], u[7];
    Box() {
      fill(l, l + 7, 0);
      fill(u, u + 7, Q);
    }
  };
  bool tighten(Box &z, const Rref &H, int passes) const {
    for (int it = 0; it < passes; it++) {
      Box old = z;
      // 把每个线性方程的已知区间反推为每个变量的新区间。
      for (int h = 0; h < H.n; h++) {
        auto &v = H.a[h];
        I l = -Q * v[6], u = l;
        FOR(j) if (v[j]) {
          l += v[j] * (v[j] > 0 ? z.l[j] : z.u[j]);
          u += v[j] * (v[j] > 0 ? z.u[j] : z.l[j]);
        }
        if (l > 0 || u < 0)
          return false;
        FOR(j) if (v[j]) {
          I c = abs(v[j]);
          int x = z.l[j], y = z.u[j];
          I q1 = v[j] > 0 ? u : -l, q2 = v[j] > 0 ? -l : u;
          if (q1 < c * (y - x))
            z.l[j] = y - int((q1 + c - 1) / c);
          if (q2 < c * (y - x))
            z.u[j] = x + int((q2 + c - 1) / c);
          if (z.l[j] > z.u[j])
            return false;
        }
      }
      for (int i = 0; i < 3; i++) {
        // 第 i 对边长的乘积等于 (a+b*t)/D。先缩 t，再缩两条边。
        I D = den[0] * den[1] / p;
        I a = A[0][i] * (den[1] / p), b = A[1][i] * (den[0] / p) - a;
        int j = i * 2, k = j + 1;
        I lo = I(z.l[j]) * z.l[k] * D, hi = I(z.u[j]) * z.u[k] * D;
        I c = a * Q + b * (b > 0 ? z.l[6] : z.u[6]), e = a * Q + b * (b > 0 ? z.u[6] : z.l[6]);
        if (e * Q < lo || c * Q > hi || !hi || !e)
          return false;
        if (b) {
          I r = e * Q - lo, s = hi - c * Q, v = abs(b) * Q;
          int ll = z.l[6], uu = z.u[6];
          if (b < 0)
            swap(r, s);
          if (r < v * (uu - ll))
            z.l[6] = uu - int((r + v - 1) / v);
          if (s < v * (uu - ll))
            z.u[6] = ll + int((s + v - 1) / v);
          if (z.l[6] > z.u[6])
            return false;
        }
        for (int t = j; t <= k; t++) {
          I g = D * z.u[t ^ 1], f = D * z.l[t ^ 1];
          if (!g)
            return false;
          z.l[t] = max(z.l[t], int(c * Q / g));
          if (f && e * Q < f * z.u[t])
            z.u[t] = int((e * Q + f - 1) / f);
          if (z.l[t] > z.u[t] || !z.u[t])
            return false;
        }
      }
      bool same = true;
      for (int j = 0; j < 7; j++)
        if (z.l[j] != old.l[j] || z.u[j] != old.u[j])
          same = false;
      if (same)
        return true;
    }
    return true;
  }
  int classify(const Row &r, const Rref &H, const Box &z) {
    int l = 0, u = 0;
    FOR(j) {
      l += r[j] * z.l[j];
      u += r[j] * z.u[j];
    }
    if (l > Q || u < Q)
      return -1;
    if (H.n == 0)
      return 1;
    I c = H.det;
    for (int i = 0; i < H.n; i++)
      c -= r[H.bs[i]] * H.a[i][6];
    I mi = 0, ma = 0;
    bool free = false;
    for (int k = H.mask ^ 63; k; k &= k - 1) {
      int j = __builtin_ctz(k);
      I d = r[j] * H.det;
      for (int i = 0; i < H.n; i++)
        d -= r[H.bs[i]] * H.a[i][j];
      if (d) {
        free = true;
        mi += d * (d > 0 ? z.l[j] : z.u[j]);
        ma += d * (d > 0 ? z.u[j] : z.l[j]);
      }
    }
    if (mi > c * Q || ma < c * Q)
      return -1;
    return free ? 1 : 0;
  }
  void dfs(const Rref &H, const vector<int> &T, Box z = Box()) {
    int d = H.n;
    calls[d]++;
    if (d == 6) {
      check6(H);
      return;
    }
    if (d == 5 && !check5(H))
      return;
    if (T.size() < 6)
      return;
#ifndef NO_INTERVAL
    if (!tighten(z, H, d <= 2 ? 2 : 4))
      return;
#endif
    U cover = 0, fixed = 0;
    vector<int> F, V;
    F.reserve(T.size());
    V.reserve(T.size());
    for (int t : T) {
      const auto &r = rows[t];
#ifdef NO_INTERVAL
      int c = H.classification(r.r);
#else
      int c = classify(r.r, H, z);
#endif
      if (c < 0)
        continue;
      if (!c)
        fixed |= r.slots;
      else
        V.push_back(t);
      cover |= r.slots;
      F.push_back(t);
    }
    if (cover != slots || V.size() + d < 6)
      return;
    if (!modSpan(F))
      return;
    // 36 个可能的位置分别为 (截线族,边长标号)。每个存在的位置都须
    // 由某一条方程覆盖。选取尚无已蕴含方程覆盖而候选数最少的位置。
    // 全部覆盖后，如果秩仍不够，就尝试所有能增秩的候选方程。
    int nbest = V.size() + 1;
    U best = 0;
    for (U s = slots ^ fixed; s; s &= s - 1) {
      U x = s & -s;
      int n = 0;
      for (int t : V)
        if (rows[t].slots & x)
          n++;
      if (n < nbest) {
        nbest = n;
        best = x;
        if (n == 1)
          break;
      }
    }
    for (int t : V)
      if (!best || (rows[t].slots & best)) {
        Rref G = H;
        if (G.append(rows[t].r) == 1) {
          if (d >= 4) {
            dfs(G, F, z);
          } else {
            vector<int> X;
            X.reserve(F.size());
            for (auto q : F)
              if (ok[t][q])
                X.push_back(q);
            dfs(G, X, z);
          }
        }
        // 对任何真正的解，它满足的首条分支等式已保留全部可能的后续。
        F.erase(find(ALL(F), t));
      }
  }
  void run(const Row &rs) {
    res = rs;
    rows.clear();
    for (auto &r : all)
      if (inner_product(ALL(r.r), res.begin(), 0) % p == 0)
        rows.push_back(r);
    vector<int> T(rows.size());
    iota(ALL(T), 0);
    if (!modSpan(T))
      return;
    int n = rows.size();
    ok.assign(n, vector<bool>(n, true));
    for (int t = 0; t < n; t++)
      for (int q = 0; q < t; q++)
        ok[t][q] = ok[q][t] = pair_ok(rows[t].r, rows[q].r);
    dfs(Rref(), T);
  }
  // 按模 p 首项向量的两种形状枚举。共同交换所有宽高后，可令第一项为 1。
  void scan() {
    if (w[2] && !dup) {
      bool exc = (w[0] * w[0] + w[1] * w[1] + w[2] * w[2]) % p == 0;
      for (int b = exc ? 0 : 1; b < p; b++)
        for (int j = 1; j < p; j++)
          for (int k = 1; k < p; k++) {
            int q = inv[mod(w[0])] * b % p;
            run({1, b, j, mod(q * w[1] * inv[j]), k, mod(q * w[2] * inv[k])});
          }
    } else {
      for (int b = dup ? 0 : 1; b < p; b++)
        for (int j = 1; j < p; j++)
          for (int k = 0; k < p; k++) {
            run({1, b, j, mod(-b * inv[j]), k, 0});
            if (!b && k)
              run({1, b, j, 0, 0, k});
          }
    }
  }
  void show() {
    cerr << p << " #" << id << " dup=" << dup << " n=" << all.size() << " calls";
    for (int i = 0; i < 7; i++)
      cerr << " " << calls[i];
    cerr << " found " << found << " distinct " << sols.size() << " sec " << sec() << endl;
  }
};
int main() {
  while (true) {
    Search q;
    if (!q.init())
      break;
    q.scan();
    q.show();
  }
}
