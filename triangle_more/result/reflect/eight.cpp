// Standard input is the output of eight.py, with no other text.
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <type_traits>
#ifdef NDEBUG
#error Keep assertions
#endif
constexpr int inverse[] = {0, 1, 4, 5, 2, 3, 6};
constexpr int inv_factorial[] = {1, 1, 4, 6, 5, 1};
int R[16][16], L[5][16], K[16][5], H[5][16], F[16][2];
int B[10][10], V[10];
template <class T> void read(T &v) {
  if constexpr (std::is_array_v<T>) {
    for (auto &a : v)
      read(a);
  } else
    assert(std::scanf("%d", &v) == 1 && v >= 0 && v < 16);
}

bool check() {
  // M_d consists of five terms per row. Keep these unmerged.
  int M[6][5][16] = {}, Y[6][16][5] = {}, J[6][5][5] = {};
  for (int h = 0; h < 16; h++)
    for (int j = 0; j < 5; j++) {
      int x = (F[h][0] * V[j] + F[h][1] * V[j + 5]) % 7;
      int q = 1;
      for (int i = 1; i <= 5; i++) {
        q = q * x % 7;
        M[i][j][h] = q * inv_factorial[i] % 7;
      }
    }
  for (int h = 0; h < 16; h++)
    for (int k = 0; k < 5; k++)
      Y[0][h][k] = K[h][k];
  for (int t = 1; t <= 5; t++) {
    int Z[16][5] = {};
    for (int x = 1; x <= t; x++)
      for (int l = 0; l < 5; l++)
        for (int h = 0; h < 16; h++)
          for (int k = 0; k < 5; k++)
            Z[h][k] += M[x][l][h] * Y[t - x][H[l][h]][k];
    for (int i = 0; i < 5; i++)
      for (int k = 0; k < 5; k++) {
        int z = 0;
        for (int h = 0; h < 16; h++)
          z += L[i][h] * Z[h][k];
        J[t][i][k] = z % 7;
      }
    if (t < 5)
      for (int i = 0; i < 16; i++)
        for (int k = 0; k < 5; k++) {
          int z = 0;
          for (int h = 0; h < 16; h++)
            z += R[i][h] * Z[h][k];
          Y[t][i][k] = (7 - z % 7) % 7;
        }
  }
  // 25 equations, 20 unknowns, three right hand sides.
  int A[25][23] = {};
  for (int t = 1; t <= 5; t++) {
    for (int u = 0; u < t; u++) {
      int shift = u == 0 ? 20 : 5 * (u - 1);
      int m = u == 0 ? 3 : 5;
      for (int h = 0; h < 5; h++)
        for (int k = 0; k < m; k++)
          A[5 * (t - 1) + h][shift + k] = J[t - u][h][k];
    }
  }
  int r = 0;
  for (int col = 0; col < 20; col++) {
    int i = r;
    while (i < 25 && !A[i][col])
      i++;
    if (i == 25)
      continue;
    if (i != r)
      std::swap(A[i], A[r]);
    for (int j = r + 1; j < 25; j++)
      if (A[j][col]) {
        int x = 7 - A[j][col] * inverse[A[r][col]] % 7;
        for (int k = col; k < 23; k++)
          A[j][k] = (A[j][k] + x * A[r][k]) % 7;
      }
    r++;
  }
  for (int i = r; i < 25; i++)
    for (int k = 20; k < 23; k++)
      if (A[i][k])
        return false;
  return true;
}
int main() {
  for (int j = 0; j < 4; j++) {
    int c, d, n;
    assert(std::scanf("%d%d%d", &c, &d, &n) == 3);
    assert(c == j / 2 && d == (j % 2 ? -2 : 2));
    assert(n == 7 + (j == 1 || j == 2));
    read(R);
    read(L);
    read(K);
    read(H);
    read(F);
    for (int i = 0; i < n; i++)
      read(B[i]);
    int total = 0;
    // Normalize the last nonzero coordinate to 1.
    for (int k = 0, size = 1; k < n; k++, size *= 7) {
      for (int a = 0; a < size; a++) {
        int q = a;
        std::copy(B[k], B[k] + 10, V);
        for (int i = 0; i < k; i++) {
          for (int b = 0; b < 10; b++)
            V[b] += B[i][b] * (q % 7);
          q /= 7;
        }
        for (int b = 0; b < 10; b++)
          V[b] %= 7;
        total++;
        assert(!check());
      }
    }
    std::printf("%d %d %d %d OK\n", c, d, n, total);
    std::fflush(stdout);
  }
}
