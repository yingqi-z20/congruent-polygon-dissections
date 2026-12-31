# 正九边形的 24 等分与保向等分族

[总入口](Existence.lean)使用 Lean 4.37.1。所有结论均沿用 [Poly.Admits](../formal/Poly/Euclidean.lean) 的欧氏平面模型。一个原型是有限个有内部的闭凸多边形的并，可以不连通、有孔。每份是整个原型的一次等距像。各份的并集恰为正多边形，各份内部两两不交。

## 结论和假设

| 结论 | Lean 入口 | 运动 |
|---|---|---|
| 正九边形可全等 24 分 | [`Poly.nonagon_twentyfour_admits`](Existence/Nine.lean) | 允许反射 |
| $n\ge3,\ k>0$，若 $k\mid n$，或 $n$ 为偶数且 $n\mid 2k$，则正 $n$ 边形可全等 $k$ 分 | [`Existence.admitsDirect_of_divisibility`](Existence/Direct.lean) | 只需旋转和平移 |
| 正 $2d$ 边形可全等 $td$ 分，$d\ge2,\ t\ge1$ | [`even_half_multiple_direct`](Existence/Direct.lean) | 上一行第二种情形的构造 |
| 正方形的任意正份数，正三角形的 $h^2$ 份，正 $n$ 边形的 $nh^2$ 份，$h\ge1$ | [`direct_square`、`direct_triangle_square`、`direct_sector_square`](Existence/Direct.lean) | 已有构造的保向接口 |

九边形主定理没有证书、一般引理或几何条件作为外加假设。它证明有限多边形原型存在，未输出原型的顶点清单。它也没有判定该例能否省去反射。

在整除族中，$k\mid n$ 时把连续扇区分组。$n=2d,\ k=td$ 时，把每条折带等宽细分，再把相对的折带按相反的编号配对。反转的是编号，每个整体的放置均为平移再旋转。此前的普通存在性结论已见 [Touch](../formal/Poly/Touch.lean) 和 [HexStripPaired](../formal/Poly/HexStripPaired.lean)。这里保留全部实际放置，逐个证明在正交坐标下形如 $z\mapsto az+b$ 且 $|a|=1$。[DirectParent](Existence/DirectParent.lean) 还给出保向版的整数化接口 `exact_parent_direct`，应用时须证明群作用和两层的放置均保向。

## 九边形主定理如何得到

对应[原稿](../odd8/nine24/证明.md)。记 $U=e^{2\pi i/9}$，$P$ 为单位外接圆上的正九边形，$Y=2P\setminus\operatorname{int}(-P)$。首先在一般位置点上求匹配，最后恢复所有边界。

1. **把几何写成分层图。** [Defs](Existence/Nine/Defs.lean)、[Generic](Existence/Nine/Generic.lean) 和 [Model](Existence/Nine/Model.lean) 定义三层 $P$、一层 $Y$ 和 18 个边号。$D_9$ 在边号上自由传递。一般点集删去经过 $\mathbb Q(U,i)$ 中的点且方向也在该域内的全部直线，证明它有全测度，并对所需运动封闭。
2. **构造配对。** [Geo](Existence/Nine/Geo.lean) 给出两侧基本域。[PairTiles](Existence/Nine/PairTiles.lean) 用四个三角形拼成两倍基本三角形。[PairMotion](Existence/Nine/PairMotion.lean) 证明 $T(x)=U^5x+1+U$ 满足 $T^9=\mathrm{id}$。[Pair](Existence/Nine/Pair.lean) 依首次离开内孔的时刻细分，核对配对的双向唯一性及所用平移，得到 `sym.Witness`。
3. **把证书变成逐点恒等式。** [Fan](Existence/Nine/Fan.lean) 把每室的有向边和解释为非负的三角形覆盖重数，无须预设输入多边形简单或凸。[RecordBase](Existence/Nine/RecordBase.lean) 验证每条记录合法且无重复，[RecordInventory](Existence/Nine/RecordInventory.lean) 从顶点和权重独立重算应有条数，排除遗漏。[Records](Existence/Nine/Records.lean) 和 [CoverSum](Existence/Nine/CoverSum.lean) 把分块相消恢复为整个源区的覆盖和整个目标区的入流，适用于所有一般点。
4. **验证严格余量。** [Cells](Existence/Nine/Cells.lean) 核对每行三组分子和、单项上界及每个零项的半平面证书。[Weights](Existence/Nine/Weights.lean) 由非负性和两侧恒等式证明非法边权为零、合法边权严格在 0 与 1 之间，且各点的出流、入流均为 1。
5. **验证路径。** [Descent](Existence/Nine/Descent.lean) 检查 30 个三角区域。3 个已在半径 $3/20$ 的中心盘内，另 27 个的路径使模长平方至少下降 $1/1000$。[Center](Existence/Nine/Center.lean) 处理换层和微小平移。[Path](Existence/Nine/Path.lean) 证明任一顶点在至多 4,041 条边内到达中心盘。随后用 $\lambda,\lambda U^3$ 张成的平行四边形约化，证明周期覆盖和生成元所需的有界路径。4,041 只界定到中心盘的阶段。
6. **得到闭集分割。** [Assemble](Existence/Nine/Assemble.lean) 调用 [整数化库的 exact_parent](../integerization/Rounding/Parent.lean)。两个稳定子的阶为 6 和 18。对第一组作半转后，$-P$ 和 $Y$ 恰好拼成 $2P$，内部不交。缩回单位外接圆并转到欧氏平面，得到同一原型的 $6+18=24$ 个像。

## 复核

使用 Python 3.10 以上版本和 [lean-toolchain](lean-toolchain) 指定的 Lean，保留同级的 `formal/`、`integerization/` 以及 `heptagon5/formal/`。在 `existence/` 下运行

```sh
lake exe cache get
lake env python3 -B tools/verify.py -j 1 --replay
```

[验证脚本](tools/verify.py) 在临时空目录按导入顺序重编译全部本地 Lean 文件，排除四个工程原有的构建目录，把警告视为错误。每个 Lean 进程只用一个线程，`-j` 限制同时启动的进程数。内存有限时建议保持 1，直接并行构建总入口可能同时启动大量证书检查。只看保向族可单独运行 `lake build +Existence.Direct:olean`。

[Audit.lean](Audit.lean) 把两个主命题写成原题的闭集覆盖和内部不交条件，并遍历依赖中的全部本地声明。允许的公理只有 `propext`、`Classical.choice`、`Quot.sound`。加上 `--replay` 后还会用 `leanchecker` 逐模块在各自导入的环境上重放本地声明。复核日志见 [verification/linux.log](verification/linux.log)。只检查本地源码范围和摘要可运行 `python3 -B tools/verify.py --sources-only`。

## 证书和范围

[证书数据](Existence/Nine/Data/) 随源码提供。10,522 行，每行 18 列，统一分母 24,576。原始表有 121,703 个正项和 67,693 个零项。Lean 检查以下 265 个分块及其串接，计算证明使用 `decide +kernel`。

| 数据 | 数量 | 分块 |
|---|---:|---:|
| 源侧端点记录 | 72,478 | 18 |
| 目标侧端点记录 | 838,684 | 205 |
| 胞腔检查 | 10,522 | 42 |

重新生成数据是可选步骤。在项目根目录运行 `python3 -B existence/tools/nine_gen.py emit` 会从[原始权表](../odd8/nine24/weights.txt)和[切室程序](../odd8/nine24/verify.py)重写 292 个 Lean 文件。原稿的[下降路径](../odd8/nine24/descent.txt)另见 [DescentData](Existence/Nine/DescentData.lean)。Lean 的结论只依赖检查过的数学性质，不需要假定 Python 生成程序正确。

表内正十边形和正十二边形的十四等分已有[坐标证明](../formal/Poly/Coordinates.lean)。其余使用配平证书的表内 30 题和表外两题尚未在本工程中完成。一般固定有理比例、整段份数和显式渐近门槛也不在上述整除族的结论内。

## 2026 年 12 月 31 日的核验范围

Linux x86-64 上使用 Lean 4.37.1 和锁定到 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` 的 Mathlib。外部依赖使用编译缓存。本地四个工程按实际导入范围从空目录编译，32 个并行任务。共检查 7,745 个本地声明，未引入新公理。

| 本地库 | 导入模块 | 声明 | 其中定理 |
|---|---:|---:|---:|
| Hepta | 32 | 684 | 526 |
| Poly | 78 | 1,698 | 1,246 |
| Rounding | 216 | 3,145 | 2,161 |
| Existence | 338 | 2,218 | 1,644 |

[日志](verification/linux.log)首行的摘要覆盖 664 个本地 Lean 模块、检查文件、三份工程配置及三个 Python 工具。计算方法为按路径排序，对各文件写出一行“小写 SHA-256、两个空格、相对项目根目录的路径、换行符”，再取整份清单的 SHA-256。

在 macOS 上另行复算了原稿的权重和路径。两次独立生成的 292 个 Lean 数据文件均与现有文件逐字节相同，共 9,892,658 字节。按上述算法、以 `Existence/Nine/Data/` 为路径起点，清单摘要为 `d337b595dca51795a8c684099fb065a505ed66800bf469a5ff7f78fdf9380310`。

[打包工具](tools/pack.py)会核对日志中的源码摘要，再生成带有 `SHA256SUMS.txt` 的复核包。包中另附原稿、生成数据所需的输入和正文引用的早期构造。核验范围以 `Existence` 的实际导入为准。重放基于各模块已导入的环境，没有从空内核重放整个 Mathlib。
