# 验证范围与复算说明

> 此页记录早期证明稿的核查范围。后续已有[完整 Lean 证明](../README.md)。

> 研究稿，未经同行评审 · [结果导读](../../RESULTS.md) · [复核范围](../../VERIFICATION.md) · [在先工作](../../PRIOR-ART.md)

本篇记录合订稿撰写时的复算情况。发布时另行复算的范围和路径见[专题说明](../README.md)。

## Lean 中的原始命题

`Hepta/Basic.lean` 取 `Plane := EuclideanSpace ℝ (Fin 2)`，将七个向量 $(\cos(2\pi i/7),\sin(2\pi i/7))$ 的实凸包定义为母图。`Polygonal` 用有限非空的有限顶点表表示原型，要求每个凸包具有非空内部。`Dissects` 要求五个等距等价映射的像的并恰好为母图，且像的内部两两不交。要在 Lean 中彻底结束本题，目标是 `¬ Hepta.Five 7`。

下列是早期归约中已通过内核检查的结论。其源文件位于 `formal/Hepta`。对这些声明运行 `#print axioms`，输出只涉及 `propext`、`Classical.choice` 和 `Quot.sound`。

| 声明（省略 `Hepta.`） | 数学内容 |
|---|---|
| `Five.layout` | 实平面原始定义给出复平面放置 |
| `Layout.partner` | 给定放置必有实际的非恒等旋转伙伴或反射伙伴 |
| `Region.tip_total` | 每个方向的端点系数和为零 |
| `Layout.equation` | 两个定向层上的带平移端点方程 |
| `Layout.shifted_kernel` | 带平移的算子有非零有限支撑核 |
| `Layout.angular_kernel` | 去掉平移后的角度算子也有此类核 |
| `Rot.seventh_kernel` | 七次幂引理，允许保留奇性 |
| `Layout.no_direct` | 不存在五个保向放置 |
| `Layout.both_signs` | 两种定向必同时出现 |
| `Layout.no_reverse_symmetry` | 原型没有反向自对称 |
| `Layout.displace` | 每一点至少有两个不同的像 |
| `Layout.vertices_in_span` | 顶点属于投影论证给出的有理子空间 |
| `Orbit.antisym` | 在七不整除周期的假设下，两层左核值相反 |
| `Mirror.Signed.specialize` | 取首个不消失的纤维矩保留专门化解 |
| `Gr.lift_det` | 同组次数有变化时奇异性沿七次幂传递 |
| `Layout.finite_angles` | 所有同向相对角有共同正周期 |
| `Layout.seven_dvd_order` | 最小正公共周期被七整除 |
| `Num.three`、`Num.four` | 三对二与四对一提升及行列式例外 |
| `Gr.propagate` | 将奇异模式提升至七的倍数或得到四整除 |
| `Layout.balanced_three` | 带符号关系和对称伙伴迫使三整除 |
| `Layout.turn_dichotomy` | 实际旋转群阶为 21 或 28 的倍数 |
| `Height.rank_bound` | 嵌入域上同时处理多个右端的秩估计 |
| `Height.residue_bound` | 剩余域上的加强估计 |
| `Lat.height_rel` | 独立单项式关系给出的素理想高度下界 |
| `endpoint_bound` | 任意有限矩阵的七顶点端点估计 |
| `direction_basis` | 旋转后七边形顶点差的独立性 |
| `Diagram.step` | 在实际二面体群中转写端点方程 |
| `Diagram.kernel_bounds` | 分式域和模五的核维数至少分别为 $4b,5b$ |
| `Diagram.stronger_bounds` | 无负视角时下界提高至 $5b,6b$ |
| `Diagram.four_modes` | 复数角度矩阵的核维数至少为 $2\varphi(m)/3$ |

这些定理依赖 Mathlib。欧氏平面、标记、截距和端点引理的源头是 [dtq1997 的三等分工程](https://github.com/dtq1997/polygon-dissection/tree/cca097a75c1275f8a2d561c9a6cfe4070d8b05ca/RegThree)，改写与扩展见 `formal/NOTICE`。进一步的有限阶字符分类、其余旋转与反射分支及其有限计算仍须按正文和验证器审阅。不能把已编译模块的成功等同于整条否定命题的内核证明。

## 计算命题与证据

以下均按随附的脚本名索引。数值区间只用于具有严格余量的判断。程序允许先用近似值选择主元或分支顺序，实际定论须由精确整数、有理数、有限域或含舍入误差的外包区间得到。

* **三加二分组。** `orbit` 的 8 个初始角带共 459,126 个末端盒。`cluster` 独立检查一个离散子情形，共 6,657 盒。`six` 共 440,848 盒，`nine` 共 678,032 盒。
* **二十八阶。** `m28` 用素数 $1000000009$，取二十八阶元 $171158390$。在十个二次型中任选六个，全部 $\binom{10}{6}=210$ 个 $1512\times792$ 矩阵的列秩均为 792。
* **四十二阶反射。** `m42` 有 84 组角度，先处理两个各 15 组的特殊类型，再对 54 组一般情形检验 $18\cdot8+30\cdot13+6\cdot54=858$ 个秩分配。中间表包含 145 条向量区间记录，允许同时包住零。
* **四十二阶旋转。** `seven/verify.py` 的 84 组角度中，$N=12$ 的 12 组产生 96 个方程组，$N=14$ 的 72 组产生 936 个，共 1,032 个。按所需齐次次数分为 $846+138+48$ 组。方向总数 $78=36+42$。几何尺度检验报告 42 条方向，失败数为零。
* **其余有限阶。** `more` 在 $84,126,\ldots,2940$ 共 69 个阶数中保留 3,767 个轨道。`constants` 和 `identities` 核对若干有理不等式与符号恒等式。
* **实轴偏移。** `offset` 覆盖两个定向和全部 128 个闭角带。原研究项目用随附源码从头复算共 298,344,016 个末端盒，未决数为零。分组汇总见 `oddsmall/certificates/offset.log`。
* **高阶角度。** `span` 检查 12 种阶数。`ap` 的 224 组区间树共有 824,421 个末端盒。`gap` 和 `smallmix` 复核角度空隙和小阶表。`chord` 三棵树的末端数为 $5999,23349,928$。`half` 的两棵树各有 1,596 个末端。`negative`、`positive`、`sectors` 依次复核负半轴、有理区域和连续顶点。

## 如何复查

在随附目录的根下执行。Python 环境须保留断言，C++17 编译器须支持有符号 128 位整数。数学依赖见 `oddsmall/requirements.txt`。以下示例中的 `new-logs` 是独立目录。

~~~sh
cd heptagon5/formal
lake build
lake env lean Audit.lean
cd ../..
python3 -B oddsmall/replay.py --quick --ubsan --save new-logs
python3 -B seven/verify.py
python3 -B recheck_offset.py -j 2 --save new-logs
python3 -B oddsmall/replay.py --check-logs new-logs
~~~

首次在空机器上运行时须先装好锁定版本的 Lean、Mathlib 缓存和 Python 依赖，详细步骤见工程说明。`--quick` 只略去另行单独运行的 `offset`。`--check-logs` 只核对已有日志的结构、覆盖编号和计数关系，不会复算数学结论。`--ubsan` 开启 C++ 未定义行为检测，它可以发现部分实现错误，不能替代正文的溢出和舍入界。

验证器会在运行过程中构造和检查局部排除理由。存档保留汇总、必要的中间表、方向数据和源码。完整复查要求实际重建穷举树。浮点预选、平台与版本可能影响选择顺序和树的大小，影响判定的严格不等式必须始终成立。
