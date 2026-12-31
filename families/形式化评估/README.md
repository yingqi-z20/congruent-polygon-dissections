# 从通用判据到具体无穷族

本页说明 [Rounding](../../integerization/README.md) 与[无穷族研究稿](../README.md)之间的接口。下列两份 Lean 草稿单独编译，不参与主库的导入。

1. **目标。** [分割定义](../../formal/README.md)允许翻面。若要证明只用旋转和平移，每个放置都要保留这一信息。将原型切成若干小块后，各块仍须共用同一个放置。
2. **图与几何。** [Hypotheses](../../integerization/Rounding/Hypotheses.lean)要求一般位置点集、周期覆盖、统一有界的路径和合适的群作用。给定一张有限网格的连通性不自动保证所有层上的这些性质。
3. **有符号部分。** [Witness](../../integerization/Rounding/Criterion.lean)需要合格的整数流或代表配对，包含散度与对称性要求。群环里的有号恒等式还需要读成满足这些条件的对象。
4. **正权部分。** [Weights](../../integerization/Rounding/Criterion.lean)要求合法域和权重由有限仿射测试决定，满足两侧和且合法边上严格介于零和一之间。有限分片给出统一余量。可测实流或任意精度的逼近本身不能代替这一步。要单独处理被强制为零或一的边。
5. **母图。** [exact_parent](../../integerization/Rounding/Parent.lean)需验证边号上的自由传递作用、两层多边形域、物理放置、覆盖和内部不交，份数由两个稳定子给出。
6. **应用边界。** [勘误](../勘误.md)修订了两阶费用及四处保向论证。以上输入仍待逐项构造。项目中的 33 项存在性论证已有[正九边形 24 等分](../../existence/README.md)在 Lean 中完整证明。其余 32 项含两份表外稿。两项[直接坐标证明](../../formal/Poly/Coordinates.lean)不需要走这条路线。
7. **两份草稿。** [Direct](草稿/Direct.lean)给出 `exact_parent_direct` 和 `dissectsDirect_iff`，在几何输入保向时保留保向结论。[Skel](草稿/Skel.lean)实现循环群表示、稳定子计数及分圆群的若干性质。`FamSkel.conditional` 在指定的几何、权重和有符号输入下给出 $n/p+n/q$ 份，仍然以这些数据为假设。正式的[保向接口](../../existence/Existence/DirectParent.lean)和[保向整除族](../../existence/Existence/Direct.lean)另行收录。带两个任意阶的一般构造仍有上述前提。

分别按两个工程的说明构建后，可在仓库根目录运行以下命令。两边使用同一锁定工具链。若 Lake 给出的搜索路径包含相对项，先在对应的工程中将它们转为绝对路径。

```sh
paths() {
  (cd "$1" && lake env python3 -c 'import os; print(os.pathsep.join(map(os.path.abspath,os.environ["LEAN_PATH"].split(os.pathsep))))')
}
export LEAN_PATH="$(paths formal):$(paths integerization)"
cd formal
lean -j1 -DwarningAsError=true ../families/形式化评估/草稿/Direct.lean
lean -j1 -DwarningAsError=true ../families/形式化评估/草稿/Skel.lean
```
