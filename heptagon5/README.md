# 正七边形能否分成五个全等部分

> 研究稿，未经同行评审 · [结果导读](../RESULTS.md) · [复核范围](../VERIFICATION.md) · [在先工作](../PRIOR-ART.md)

[合订稿 PDF](../output/pdf/正七边形的全等五分.pdf) · [命题和量词](manuscript/theorem.md) · [分支总表](../oddsmall/分支总表.md) · [独立审阅入口](../seven/审阅.md) · [本版复核](../VERIFICATION.md)

**研究稿主张不可能。** 五份可以不连通、可以有孔，允许反射。每份只能以整体搬动。文章将假想反例归约为母图对称联系的两份，再分旋转和反射两支处理。共同归约、分类和数值外包均应单独审阅。

## 先检查什么

1. [定向与伙伴](../oddsmall/orientation.zh.md)和[秩下界补证](manuscript/height.md)给出共同入口。区分母图对称作用在集合上的等式与两次放置之商恰为该对称的断言。
2. [旋转分支](../seven/证明.md)按无反射伙伴的假设分析。42 阶的 78 个方向中，36 个会产生反射伙伴，其余 42 个再检验尺度。独立的[定理 14](../oddsmall/m42.zh.md)可用于已经出现反射伙伴的 42 阶情形。
3. [反射分支](../oddsmall/README.md)继续处理小阶、大阶与角带。完整重算方式见[计算说明](manuscript/checks.md)。本次发布核对了所有角带的既有日志，并选择其中六带重新计算。

## Lean 到了哪一步

[形式化工程](formal/)锁定 Lean 和 Mathlib 版本。本版固定到 `Hepta.RankTheorem`，在[入口](formal/Hepta.lean)编译 79 个 `Hepta/` 源模块，并扩展[公理检查](formal/Audit.lean)。本版在合订稿列出的声明之外还检查了格、端点和角度图的三个辅助声明。

- 从实平面的定义推出对称伙伴、五个保向放置不可能、旋转群有限且阶为 21 或 28 的倍数等。后文更强的阶数和分类仍有手写步骤。
- [端点方程的条件秩界](formal/Hepta/SevenRank.lean)以列和模五、右端、顶点差线性无关与方程可解等为假设。令 $b$ 为指标组数，$j$ 为列数，无负像时 $d=6$，允许负像时 $d=5$。结论是分式域秩至多 $j-(d-1)b$，模五秩至多 $j-db$。
- [角度图与核维数](formal/Hepta/RankTheorem.lean)将上述界用于七边形放置。取非零公共周期 $m$ 且 $7\mid m$，用[按定向选取的两个角度原点](formal/Hepta/Diagram.lean)归一化。当五个放置实现给定布局时，令 $b=\varphi(m)/6$，带平移矩阵在分式域上的核维数至少 $4b$，角度矩阵模五至少 $5b$，任意域上的角度矩阵至少 $4b$。额外要求 $m$ 为奇数且轴参数的 $m$ 次幂不等于 $-1$ 时，前两界可加强到 $5b$、$6b$。后续字符分类和两支排除仍需审查。
- [公理输出](../audit/lean-check.txt)涵盖 62 条声明。尚无 `¬ Hepta.Five 7` 的完整内核证明。数值验证器也是独立于 Lean 的程序。

在 `heptagon5/formal` 中运行 `lake build` 和 `lake env lean Audit.lean`。首次构建需按 `lean-toolchain` 配置 Lean，并取得锁定依赖。可用 `lake exe cache get` 获取 Mathlib 缓存。仓库不附带本机构建产物。

基础几何等代码改编自 [dtq1997 的 RegThree](https://github.com/dtq1997/polygon-dissection/tree/cca097a75c1275f8a2d561c9a6cfe4070d8b05ca/RegThree)。详见 [NOTICE](formal/NOTICE)、[Apache 2.0 许可](formal/LICENSE)和[源码比对](../audit/comparison.txt)。本页和合订稿均未经同行评审。
