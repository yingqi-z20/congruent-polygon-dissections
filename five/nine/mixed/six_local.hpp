// Shared orbit masks and interval isometries for cases A, B1 and B2.
// Slot i+6s represents R^s eta^i z. All values in this file are integers.
#pragma once
#include <algorithm>
#include <array>
#include <cmath>
#include <complex>
#include <cstdio>
#include <ctime>
#include <utility>
#include <vector>
using namespace std;
#include "../direct/balls.hpp"
using namespace nine;
struct Auto {
  int type, beta, alpha;
  unsigned all = 0, q[12] = {}, Y[6] = {}, Z[6] = {}, M[2][2] = {};
  int mate[12], id[12], A[6], B[6];
  Auto(int ty, int be) : type(ty), beta(!ty ? be : 1), alpha(ty ? be : 0) {
    for (int i = 0; i < 12; i++) {
      mate[i] = type == 0 ? (i + 6) % 12
                          : (type == 1 ? i / 6 : 1 - i / 6) * 6 + (i + 3) % 6;
    }
    int nk = 0;
    for (int i = 0; i < 12; i++)
      if (i < mate[i]) {
        id[i] = id[mate[i]] = nk;
        A[nk] = i;
        B[nk++] = mate[i];
      }
    for (int g = 0; g < 4096; g++) {
      int y[12];
      bool ok = true;
      int s = type ? 2 : 1;
      auto b = [=](int i) { return g >> i & 1; };
      for (int j = 0; j < 12; j++) {
        y[j] = b(j / 6 * 6 + (j + s) % 6) + b(j / 6 * 6 + (j + 6 - s) % 6) +
               b((j + 6 * beta) % 12);
        if (y[j] > 1) {
          ok = false;
          break;
        }
      }
      if (!ok)
        continue;
      for (int h = 0; h < (type ? 4 : 1); h++) {
        int x[12] = {};
        for (int i = 0; i < 12; i++)
          x[i] = (type ? (h >> (i % 2) & 1) : 1) - y[i];
        bool good = true;
        for (int i = 0; i < 12; i++)
          if (x[i] < 0 || x[i] != x[mate[i]])
            good = false;
        if (!good)
          continue;
        check(all < (1u << 31) - 1);
        unsigned bit = all + 1;
        all |= bit;
        if (type)
          for (int i = 0; i < 2; i++)
            M[i][h >> i & 1] |= bit;
        for (int i = 0; i < 12; i++)
          if (b((i + 6 * alpha) % 12))
            q[i] |= bit;
        for (int i = 0; i < 6; i++) {
          if (y[A[i]])
            Y[i] |= bit;
          if (x[A[i]])
            Z[i] |= bit;
        }
      }
    }
    check(nk == 6);
    check(__builtin_popcount(all) == (ty ? 23 : 16));
  }

  Polygon poly;
  D shift, u[2], t[12], r[6];
  void setup(I a, I b, I d, I wc, I wt, int angle) {
    I c = a, x = b, y = d, cw = wc, tw = wt;
    shift = {c, 0, cw};
    u[0] = unit(angle * H / 2);
    u[1] = u[0].conj();
    for (int i = 0; i < 6; i++)
      r[i] = unit(i * H * 3 / 2);
    D w{x, y, (tw * 3 + 1) / 2};
    for (int i = 0; i < 12; i++)
      t[i] = (i < 6 ? w : w.conj()).rot(r[i % 6].conj());
  }
};
