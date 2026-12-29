#pragma once
#include "cyclic.hpp"

// Check the formal low-degree continuation and the interval balance on
// actual (small) integer lifts, without assuming that the physical middle
// contains a complete period. Does not take part in the exclusion.
struct FlowCheck {
  I cases = 0, nonempty = 0, zero = 0, general = 0, half = 0, narrow = 0;
  void verify_sample(int h, int a, int b, const vector<int> &P, const vector<int> &V,
                     const vector<int> &S, const vector<int> &T) {
    ++cases;
    const int c = b - 2 * a, d = h + a - 2 * b, f = c + d;
    const int n = 2 * a, k = T.size();
    const int R = P.back(), B = 6 * h;
    vector<int> low(B), counts(n), p(B), v(B), cross(n), left(n), right(n);
    for (int i : P)
      p[i] = 1;
    for (int i : V)
      v[i] = 1;
    int top = 0, start = f + a;
    for (int i : S) {
      ++counts[i % n];
      ++low[i];
      ++low[i + a];
      --low[i + d];
      top = max(top, i + a);
      for (int j = i + n; j < c + n; j += n)
        verify(p[j] && v[j]);
    }
    for (int i : T) {
      ++counts[i % n];
      --low[i + d];
      top = max(top, i + d);
      start = min(start, f + i);
    }
    // Exact division by (1-X^d)(1+X^a), through degree 6h-1.
    for (int i = d; i < B; ++i)
      low[i] += low[i - d];
    for (int i = a; i < B; ++i)
      low[i] -= low[i - a];
    for (int j = 0; j < start; ++j)
      verify(low[j] == p[j]);
    for (int j = max(0, top - a); j < B - a; ++j) {
      verify(low[j] + low[j + a] == 1);
      verify(low[j] - low[j + d] == counts[j % n] - counts[(j + a) % n]);
    }
    for (int i = max(0, top - a); i < start + a; ++i)
      if (top - a <= i + a && i + a + d <= start) {
        int in = 0;
        for (int j = i; j < i + a; ++j)
          in += counts[j % n];
        verify(k <= in && in <= k + d);
        ++half;
      }
    if (!k)
      return;
    ++nonempty;
    int m = (c + a) / n, rho = n * m - c;
    auto walk = [&](int i, int step) {
      for (int j = min(i, i + step); j < max(i, i + step); ++j) {
        int pos = (j + n) % n;
        ++(step < 0 ? left[pos] : right[pos]);
        cross[pos] += step < 0 ? -1 : 1;
      }
    };
    for (int i : T)
      walk(i, d - rho);
    for (int i : S)
      walk(i, -rho);
    for (int z : cross)
      verify(z * n == k * d - (2 * k + d) * rho);
    if (cross[0])
      return;
    ++zero;
    verify(rho > 0 && 2 * rho < d && k * (d - 2 * rho) == rho * d);
    const int H = *min_element(T.begin(), T.end());
    const int beta = R - b;
    // Use just the interval hypotheses in section 2 of 半周期.md.
    if (H <= a + d || H > 2 * a || beta >= a || *max_element(S.begin(), S.end()) > H + beta)
      return;
    ++general;
    int small = 0, large = 0;
    for (int i : S) {
      small += i <= beta - rho;
      large += H + rho <= i && i <= H + beta;
    }
    verify(2 * small == k + d && small == large);
    verify(H <= a + beta || c <= a + beta);
    if (start - (top - a) < 2 * a)
      ++narrow;
  }
  void report() const {
    cout << "continuations " << cases << " half-period tests " << half << " k>0 "
         << nonempty << " balanced " << zero << " clusters " << general << " short "
         << narrow << '\n';
  }
};
