# 整数化引理与精确配平的 Lean 证明

这里证明了[引理 E](../families/整数化.md)、[整格坐标与分离覆盖](../families/整格坐标.md)所需的几何结论，以及[精确配平判据](../families/精确配平判据.md)从证书到多边形分割的通用步骤。主库只依赖 Lean 和 Mathlib。已有正多边形定义的兼容性另行检查。

**引理 E 的直接入口是 [`lemma_E_local`](Rounding/Observation.lean)**。在可能不连通的有向多重图上，它给出一张统一的有限表。每条边只读其起点周围的有限带标号诱导子图，结果为整数 0 或 1，且每个顶点的出量减入量不变。严格实流及闭走分解均只出现在正确性假设里。

**几何应用从 [`exact_balance`](Rounding/Criterion.lean) 开始**。给定整数流或代表配对、严格分片权重及几何条件，边号上传递的有限正交群得到等变完美匹配。若边号作用还自由，各层是闭多边形域，则同一原型分别铺满一对源层、目标层。再给出两层在缩放母图中的拼合关系，就能得到完整分割。

[证明说明](证明说明.md) · [核验记录](核验记录.md) · [总入口](Rounding.lean) · [独立命题检查](GoalCheck.lean) · [无限格图测试](GridCheck.lean)

## 选择接口

下表省略共同前缀 `Rounding.`。在项目里 `import Rounding` 可导入全部主定理。

| 要使用的结论 | Lean 入口 | 主要输入或输出 |
|---|---|---|
| 只需零一流存在 | [`Graph.GridBound.integerize`](Rounding/GridBound.lean) | 每个分量一套坐标，度数、纤维、跨度、短路及流的界。无需列出有限集、预给距离和初始染色 |
| 在不同根采用不同坐标 | [`Coordinates.exists_binary`](Rounding/WholeGraph.lean) | 根坐标可随根改变，不比较不同根的轴 |
| 所有图共用一个局部规则 | [`lemma_E_local`](Rounding/Observation.lean)、[`lemma_E_global`](Rounding/WholeGraph.lean) | 前者直接读取无距离表的有限邻域。后者保留批次大小的放大盒不等式 |
| 查看逐批整数优化 | [`integerization_int`](Rounding/Matching.lean)、[`integerization`](Rounding/Integerize.lean) | 单分量版，给出逐批结果、零一性及散度等式 |
| 指定二分图入选度数 | [`Coordinates.output_demands`、`output_perfect`](Rounding/WholeMatching.lean) | 只需检查实流的星和。每点需求为 1 时得到完美匹配 |
| 从商图提升匹配 | [`Graph.Perfect.lift_invariant`](Rounding/MatchingLift.lean)、[`Orbit.Action.componentIso`](Rounding/OrbitComponent.lean) | 保留有向边身份、重边及群作用 |
| 从平面数据构造整格图册 | [`lattice_projection`](Rounding/Saturation.lean)、[`Lattice.uniform`](Rounding/Lattice.lean)、[`Pattern.Symmetry.Hypotheses.geometry`](Rounding/Hypotheses.lean) | 允许周期格不饱和。分圆情形可用 `Hypotheses.cyclotomic` |
| 取加厚盒内的路、分离网及唯一归属 | [`Charts.thick_rectangle`](Rounding/Rectangle.lean)、[`Atlas.large_net`](Rounding/LargeNet.lean) | 允许各轴边长不同。分离网使用原稿 D.1 的半径 |
| 读取有限格点集上方的全部短路 | [`Pattern.Symmetry.Geometry.pathData_finite`、`pathData_piecewise`](Rounding/PathData.lean) | 一组有限仿射测试决定坐标轴、全部原像及指定长度以内的带标号走法 |
| 由分片代表配对生成整数流 | [`Pattern.Symmetry.Representatives.signed_flow`](Rounding/PairCertificate.lean) | 给出实际有符号流，允许负值及大于 1 的值 |
| 平均并提取短闭走 | [`Haar.finite_average_metrizable`](Rounding/Haar.lean)、[`Graph.balance`](Rounding/Balance.lean) | 同时控制全部相位，误差可选到严格余量以内 |
| 等变匹配、取闭包 | [`Pattern.Symmetry.exact_balance`、`exact_dissection`](Rounding/Criterion.lean) | 在共同的一般点集上选边。闭包结论包含精确覆盖与内部不交 |
| 回到物理坐标并拼成母图 | [`Pattern.Symmetry.exact_physical`](Rounding/Application.lean)、[`exact_parent`](Rounding/Parent.lean) | 换回各层原点后，份数为两层稳定子阶数之和 |
| 对接旧项目 | [`Tiling.dissects_iff_admits`](compat/Poly.lean) | 对 `0 < n`，标准母图上的 `Tiling.Dissects` 与 `Poly.Admits n k` 等价 |

## 假设与范围

- 图的顶点、边以及闭走索引可以是无限类型。固定参考方向，逆走取负。绝对拥塞按正反两向的**全部经过次数**计费。见 [`Graph.CircuitSum`](Rounding/CircuitBasic.lean)。
- 先固定维数 $d\ge2$、统一整数上界 $B\ge1$、闭走长度上界 $k$、拥塞界 $M$ 和严格余量 $\varepsilon>0$。尺度和批次数与图及初色数无关。**给定初色数后**，表与读取半径也对所有图和流统一。
- 局部规则的输入包含给定距离以内能区分顶点的有限初色，以及区分同源边的端口号。[初色存在性](Rounding/InitialLabels.lean)可作任意选择。几何应用中另行[构造有限仿射分色](Rounding/PatternColour.lean)，使输入本身也由有限比较决定。
- 配平证书需要满足 [`Hypotheses`](Rounding/Hypotheses.lean)、[`Witness` 和 `Weights`](Rounding/Criterion.lean)。只给实数流的可测性或只有零散度，都不足以调用这些入口。若输入的一般点集只删去可数条直线和点，输出保留这一性质，见 [`OffLines`](Rounding/GeneralPosition.lean)。
- 这是**有限规则的存在性证明**。Lean 使用经典选择处理同价解与查表，未生成巨大的表或多边形顶点列表。统一尺度对充分大的整数底数构造，不给出可变维数下的单指数或双指数界。
- 本库没有把任何一个具体题号的权表、路径表或母图放置当成已在 Lean 中验证的输入。也不含把任意可测实流替换为有限分片严格实流的独立分析论证。

## 复核

使用 Lean 4.37.1、锁定的 Mathlib 提交和 Python 3.10 以上版本。首次在没有依赖缓存的目录里执行时可先运行 `lake exe cache get`。在 `integerization/` 中执行以下命令。

```sh
python3 -B tools/verify.py --sources-only --poly
python3 -B tools/verify.py --strict --poly --fresh
```

第一条只检查文件摘要及导入闭包。第二条构建总入口，另在空目录从源码重编译，警告视为错误，审计全部本地声明，检查原命题与无限图例子，重编译旧接口所需的定义，最后在新内核中重放主库及导入。可用 `-j 2` 限制并行任务数。

只使用主库时可去掉 `--poly`。这时无需相邻的 `formal/` 和 `heptagon5/`。压缩包已包含兼容检查所需的 18 个旧源文件，沿用工作区相对路径，解压后从 `integerization/` 运行即可。包中另附三份中文原稿，原稿中链接到其他研究目录的材料仍在完整工作区中。

```lean
import Rounding

#check Rounding.lemma_E_local
#check Rounding.Graph.GridBound.integerize
#check Rounding.Pattern.Symmetry.exact_balance
#check Rounding.Pattern.Symmetry.exact_parent
```
