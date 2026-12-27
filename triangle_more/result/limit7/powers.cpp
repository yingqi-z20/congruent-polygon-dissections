#include <cstdint>
#include <cstdio>
#include <vector>
// 奇素数 p 上检查三个整数比的 p−1 次幂，模 p²。
using u = uint64_t;
using w = __uint128_t;
u powmod(u x, u n, u m) {
  u b = 1;
  while (n) {
    if (n & 1)
      b = w(b) * x % m;
    x = w(x) * x % m;
    n >>= 1;
  }
  return b;
}
int main() {
  constexpr int N = 100000000;
  std::vector<bool> sieve(N + 1, true);
  for (int i = 2; i * i <= N; i++)
    if (sieve[i])
      for (int j = i * i; j <= N; j += i)
        sieve[j] = false;
  int count = 0;
  for (u p = 5; p <= N; p++)
    if (sieve[p]) {
      ++count;
      for (u a : {4, 5, 6})
        if (powmod(a, p - 1, p * p) == powmod(7 - a, p - 1, p * p))
          printf("%llu %llu\n", (unsigned long long)p, (unsigned long long)a);
    }
  fprintf(stderr, "%d\n", count);
}
