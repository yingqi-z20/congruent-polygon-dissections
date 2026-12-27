// 探索性整数角筛选，输出所有仍未排除的分支。不可据此断言整个正中心分支。
#include "posdual.hpp"
#include <ctime>
int main() {
    constexpr int grid = 256, R = 7;
    Local G(R, false);
    G.budget = 250;
    int total = 0, failed = 0, cap = 0;
    for (int a = 0; a <= 11; a++)
        for (int b = 0; b <= 11 - a; b++)
            if (a + b)
                for (int side = 0; side < 2; side++)
                    if (a == b || side == (a > b))
                        for (int l = 0; l < 11; l++) {
                            int radial = a + b > 2;
                            Dual::Positive T(G, a, b, l, grid, side, radial);
                            T.limit = 200;
                            total++;
                            if (!T.run())
                                continue;
                            failed++;
                            if (T.calls > 200)
                                cap++;
                            printf("%d %d %d %d %d %d\n", a, b, l, side, radial, T.calls);
                        }
    printf("all %d unresolved %d cap %d\n", total, failed, cap);
}
