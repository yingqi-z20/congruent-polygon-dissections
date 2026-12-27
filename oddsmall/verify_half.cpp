// 定理 27 的半周特例。使用定理 26 的同一套整数半空间运算。
#define CHORD_LIBRARY
#include "verify_chord.cpp"

struct HalfTest {
    int sign;
    I calls=0,leaves=0;
    int depth=0;
    void solve(Box box,int step=0) {
        calls++;
        if (!View(box,2,sign).possible(false)) {
            ++leaves;
            depth=max(depth,step);
            return;
        }
        check(step<22);
        int j=box.angle(1).r>box.angle(0).r;
        Box next=box;
        next.hi[j]=box.lo[j]=box.angle(j).m;
        solve(next,step+1);
        solve(box,step+1);
    }
    void run() {
        solve(Box{{7*K/16,-T,0},{3*K/4,T,0}});
        printf("sign=%d nodes=%lld leaves=%lld maxdepth=%d\n",
               sign,(long long)calls,(long long)leaves,depth);
    }
};

int main() {
    HalfTest{1}.run();
    HalfTest{-1}.run();
}
