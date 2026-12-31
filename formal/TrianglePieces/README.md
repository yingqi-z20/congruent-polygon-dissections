# 原型的最小三角形片数

本目录形式化了[《片数与可判定性》第 3 节](../../decidability/片数与可判定性.md)。入口是 [TrianglePieces.lean](../TrianglePieces.lean)，命名空间是 `Poly.Pieces`。可独立核验，原有 `Poly` 库的入口和归档清单保持不变。

## 定理

[Statement.lean](Statement.lean) 中的 `HasTriangleCount n k t` 表示正 $n$ 边形被分成 $k$ 个全等的原型，每个原型由恰好 $t$ 个非退化闭三角形剖成。它直接使用欧氏平面上的 `Poly.Cuts`。每次放置只用一个作用于整个原型的等距变换，允许反射。两层覆盖均要求集合相等且内部两两不交，允许不连通、孔洞和 T 形接缝。

对 $n\ge3$，`triangle_bounds` 证明

$$
kt\ge n-2,\qquad k\ge3\Longrightarrow kt\ge n,\qquad
k\nmid 2n\Longrightarrow (k-1)t\ge n-3.
$$

若 $k\mid 2n$，`triangle_minimum` 进一步给出

$$
\mu(n,k)=\begin{cases}
 n-2 & k=1,\\
 \lceil(n-2)/2\rceil & k=2,\\
 \lceil n/k\rceil & k\ge3.
\end{cases}
$$

这里 `triangleFormula` 用自然数除法写出右端，`ceilRatio_le_iff` 证明向上取整的等价刻画。主定理用 `IsLeast` 表述，包含达到最小值的构造 `triangle_attained` 和任意可行片数的下界 `triangleFormula_le`。`triangle_budget_iff` 给出同一整除条件下「至多 $t$ 片」的充要条件。对 $k\nmid 2n$，本定理只给必要条件。

## 证明路线

1. [Angles](Angles.lean)、[Balance](Balance.lean)、[Frame](Frame.lean) 和 [Diagram](Diagram.lean) 从可加的边端点量得到逐点角和模 $\pi$ 的等式。角和一旦严格超过母图在该点的需求，就至少多出 $\pi$。这样无需预先约定接缝形状。
2. [Centers](Centers.lean) 证明不同的逆像圆至多有两个公共点，从而得到非整除时的强化下界。[Zero](Zero.lean) 排除 $k\ge3$ 且 $kt=n-2$。
3. 若 $k\ge3$ 且 $kt=n-1$，则 $k\nmid2n$，强化下界迫使 $t\le2$。[Lens](Lens.lean) 和 [Two](Two.lean) 用公共弦对应的两个钝角排除 $t=2$。[Sides](Sides.lean) 和 [One](One.lean) 用支撑线和全等三角形三边平方和的不变性排除 $t=1$，得到 `Diagram.sharp_lower`。
4. [VertexFan](VertexFan.lean) 通过有向边消去证明顶点扇形剖分。[Bisect](Bisect.lean) 证明对称扇形可以沿对称轴分成两份，只有居中的单个三角形需要再切开。[Construction](Construction.lean) 把这个引理同时用于顶点扇形和连续中心扇区，给出达到各个下界的分割。

## 核验

在 `formal/` 目录运行

```sh
bash TrianglePieces/verify.sh
```

脚本沿用本工程的 Lean 工具链和依赖，缺少直接依赖的编译产物时会先调用 Lake 构建。随后按依赖顺序用 `-DwarningAsError=true` 编译 15 个证明模块，运行 [Check.lean](Check.lean)，并用 `leanchecker --verbose TrianglePieces` 在各自的导入环境中逐模块重放。完成后可在 `lake env lean` 下使用 `import TrianglePieces`。

本次在 Lean 4.37.1 上通过了以上检查。9 个例子覆盖边界值、奇偶边数、整扇区与半扇区，以及两种下界的排除实例。公理审计遍历导入的 `TrianglePieces`、`Poly`、`Hepta` 三组模块的公开和私有声明，只允许 `propext`、`Classical.choice` 和 `Quot.sound`。本次没有重放整个 Mathlib 依赖闭包。如需连同导入依赖一起在全新内核环境中重放，运行 `bash TrianglePieces/verify.sh --fresh`。
