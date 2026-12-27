# 正十一边形正中心末支的整数角试算

> 研究稿，未经同行评审 · [结果导读](../../RESULTS.md) · [复核范围](../../VERIFICATION.md) · [在先工作](../../PRIOR-ART.md)

**这是一项未完成的筛选。** 与 [主分支](../../five/mixed/) 对照使用。只考虑 $c>0$、$Y$ 覆盖 $p_0$ 邻域且 $X$ 同时接触 $p_1,\ldots,p_5$ 的情形，对应 $m=0,d=4$。$p_1$ 允许同时被 $Y$ 接触。只取保向角 $a,-b$ 和 $X$ 角 $\theta$ 各自距整数不超过 $1/256$ 的盒。角度单位为十一分之一周。尚未覆盖该分支所有角度。

[试算代码](posdual.hpp) 沿用 [定理 39](../negative11.zh.md) 的整数角归一化和局部占用搜索，把 $z$ 改为 $c>0$，相应翻转母图中心平移系数。在 $p_0$ 的占用轨道中，排除零角两侧一单位内的非零角位。母图最远顶点保证 $X$ 在 $p_5$ 有完整切角。若 $a+b>2$ 由整个盒保证，还用引理 38 的半周空隙上界，此时 $p_3,p_4$ 也有完整切角。利用法向弧重叠条件时没有假定 $p_1,p_2$ 的切角完整。

从 oddsmall 目录重放。

~~~sh
c++ -std=c++17 -O3 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=undefined positive11_trial/verify.cpp -o /tmp/positive11-trial
/tmp/positive11-trial
~~~

[上次输出](unresolved.txt) 的每一行依次为 $a,b,\theta$ 的名义整数、side、radial、搜索调用数。side 为零表示 $a<b$，为一表示 $a>b$。radial 为一表示整个盒保证 $a+b>2$。共试算 902 组，尚有 371 组未排除，其中 314 组耗尽当前 200 次搜索预算。它们均未必对应几何解。普通编译和 UBSan 编译的未决列表相同。尚未独立审查该试算的全部附加条件，不能把数值作为已证明的分支结论。

若续研，先与主分支已通过的普通角度格求交，优先处理仍出现在主分支未决表中的整数角邻域。这里的程序还需同目录的两个源码文件及上级目录的 negative11/base.hpp、negative11/local.hpp、negative11/normalize.hpp。
