# 复核说明与可重放记录

[首页](README.md) · [逐题证明](证明目录.md) · [结果导读](RESULTS.md) · [原创性对照](PRIOR-ART.md) · [校验清单](SHA256SUMS)

2026-12-27 复核。逐题结果以当天整理的研究资料为底本。七边形部分同步至 19:25（UTC+8）的 118 页合订稿和该稿采用的 `Hepta.RankTheorem` 工程。尚未纳入该工程入口的在研模块留待后续复查。下表区分本次从输入重新计算、独立实现的检查、只核对归档的部分和仍需数学审阅的步骤。所有手稿均未经同行评审。正文保留的早期计算记录只代表相应研究阶段。

| 对象 | 本版实际做过的检查 | 不能从检查直接推出什么 |
|---|---|---|
| [30 个正面案例](baseline/proofs.csv) | [56 个脚本](audit/positive.txt)全部重算通过。另做[两套坐标交叉检查](audit/explicit.txt)和[28 份权表独立读数](audit/weights.csv) | 后 28 项没有最终整份坐标，需审分片、等变性、路径和整数化 |
| [正七边形 5 份](heptagon5/README.md) | [旋转分支](audit/rotation.txt)与[共同和反射分支中的 18 项](audit/reflection.txt)重算。第 19 项核对 128 带既有日志，重算 6 带。[Lean](audit/lean-check.txt)核对 62 条声明 | 全部计算与正文的衔接、分类的穷尽性和舍入控制仍需审查。没有完整形式化否定定理 |
| [正三角形 7 份](triangle7/交接.md) | [主脚本](audit/tri-direct.txt)、[补充步骤](audit/tri-extra.txt)与混合定向局部证书，详见下文 | 两个排除稿都有限定条件，未排除任意反射与转角 |
| [正十一边形 5 份](five/README.md) | [核对日志与参数域表](audit/five.txt)，八组已排除，两组仍未决 | 没有重建这一专题的全部区间树。960 与 588 是参数域个数 |
| [可判定性](decidability/README.md) | [运行整数、覆盖、布线和求解器检查](audit/decision.txt)，另跑[两个大数例子](audit/demo.txt) | 算术条件到几何结论的充分性及密度估计仍依赖证明 |

## 正面结果如何重放

在仓库根目录运行。正例使用 Python 3.10 以上标准库，本次用 Python 3.14.7。保留断言，勿用 `-O` 或设置 `PYTHONOPTIMIZE`。完整命令包含费时的重算，可先按题号选择。

```sh
python3 -B baseline/check.py baseline/initial.csv
python3 -B 复核.py --list
python3 -B verify.py explicit
python3 -B audit/check_examples.py
python3 -B 复核.py 9,21 24,20 30,22
python3 -B 复核.py
python3 -B audit/weights.py > weights-current.csv
cmp weights-current.csv audit/weights.csv
```

`--list` 只核目录、脚本和基线。无题号的 `复核.py` 运行两个坐标程序、28 个权重程序和 26 个路径程序。发布时按题号并行调用，按清单顺序合并输出，去掉耗时后与原研究组运行结果相同。`verify.py flows` 读取同一清单，仅运行后 54 项。`verify.py` 不带参数会另做若干专题检查，不涵盖下文全部独立入口。

## 十四等分的两种检验

[十边形](concrete/10-14/check.py)和[十二边形](concrete/12-14/check.py)各自的核验器检查简单性、方向、面积和有向端点抵消。按直线从无穷远累加端点，就得到每一小段的有向边界重数。重合边与细分边由此统一处理。所有像之和扣除母图后，没有边界跳跃，在无穷远又为零，因而在各开室覆盖正确。

[另写的核验器](concrete/crosscheck.py)只读同一份坐标表，独立实现运动与覆盖检查。用整数对表示 $a+b\sqrt D$。十边形取 $D=5$ 和坐标 $(4\Re z,4\Im z/\sin(\pi/5))$，十二边形取 $D=3$ 和坐标 $(\Re z,\Im z)$。十边形的坐标变换对所有集合相同，保留包含、不交和面积相等关系。每个简单多边形先剖成三角形，再按整份的运动生成全部像。

| 构造 | 三角形总数 | 去重顶点 | 包围盒筛选后检查的三角形对 |
|---|---:|---:|---:|
| 正十边形 14 份 | 14,546 | 8,815 | 29,732 |
| 正十二边形 14 份 | 14,280 | 9,145 | 32,974 |

逐顶点检查母图的全部闭半平面。将横纵坐标分别精确排序，排除包围盒内部不相交的三角形对。对余下每一对，在两个三角形的边中找出一条分离直线，允许边界接触。最后核对总面积。有限个闭三角形的并为闭集，若未覆盖母图的某一点，其相对开邻域内会缺少正面积，故这些检查足以证明覆盖。

还在临时副本中分别删除首行、额外追加首行。两组数据、两类修改和两种检查组成的八次测试均被拒绝。运行 `python3 audit/check_examples.py` 可重做这些测试并检查离线图的数据。HTML 和 SVG 只作展示。

## 28 个存在性证明的有限证据

[独立读表程序](audit/weights.py)不导入研究者的几何程序。它依各表编码核对分母、行数、存储宽度、分子范围与总和，能直接按层解码时再检查层和。$(9,21),(9,30)$ 的行内省去了边号，独立程序只能检查三层的总和。方向复原、合法支撑、目标覆盖和路径仍由各题程序检查。

28 表共 **5,343,603 行**，其中有 **31,397,706 个严格介于 0 和 1 的权重**，另有 237 个单位权。未发现负权或大于 1 的权。各表稀疏度、层数与零值编码不同。`stored_zero` 仅计显式存储的零，可能是非法方向的空位，也可能是合法零权。完整统计见 [CSV](audit/weights.csv)。

| 题号 | 单位权表项 | 在何处转入严格余量的情形 |
|---|---:|---|
| [(16,20)](even6/c16/proof/证明.md) | 58 | 正支撑中先处理[一致有界的有限分量](even6/c16/路径论证.md) |
| [(24,18)](even6/c24b/proof/证明.md) | 3 | 第 3 节处理剩余点的有限分量和正权路径，第 4 节再做匹配 |
| [(30,22)](hexagon/thirty22/证明.md) | 176 | 第 3 节先匹配单位权边和孤立偶环，第 5 节的带符号需求按余图处理 |

这里数的是表项。一格可以代表整块区域。因两端权重和为 1，单位权边的两端没有其他正权边，去掉零权后它自成分量。反过来，单位权为零也不保证所有合法边都有正权，仍须看各文如何限制支撑，例如 [(30,18)](even6/c30b/proof/证明.md)。

### 对共用证明的检查

沿[配平判据](families/精确配平判据.md)、[整格引理 D](families/整格坐标.md)、[整数化引理 E](families/整数化.md)核查了下列衔接。这些是对论证的检查，尚未独立重建每个案例的等变选路和全部无限图证明。

1. **有限窗口的可行性。** 窗口外固定整数流后，剩余散度为整数。总越界量小于 1 才能用割两侧的整性推出所有割条件。把可行整数流与近似实流的差按符号拆为正圈流，修正每一条越界边时只用实际所需的圈权。各边向可行端点单调移动，所用总权不超过初始总越界量，故核心仍有余量。
2. **从割到能量。** 核心两侧规模为 $a,b$ 时，标准坐标路给出 $ab/O(L^{d+1})$ 条收紧割边。必须使用环流守恒，才可把绝对过割量的一半作为出割量。按文中的窗口分层，这一步给出距离界 $O(L\log L+WL^{d-1})$。代入 $\theta=\delta/(20d)$，第 4 节两项的幂指数为 $-\delta/4+2d\theta=-3\delta/20$ 与 $d\theta-\delta/4=-\delta/5$，均为负。
3. **有限性。** 每批后指数变为 $\delta/(40d)$，只能对与尺度 $L$ 无关的有限批数作这种迭代。引理 D 将有限挠元留在纤维内，给出大盒覆盖。还要核对商图的自由作用、窗口选择的分片性质及从一般点提升到闭多边形并的步骤。只给一个可测匹配不足以完成本题。
4. **具体例子。** 对 $(30,22)$，代入文中 $A=3d/2,B=4d,K=11d/2$ 得 $11(A^2-B^2+K^2)=6K^2$，故两侧面积比恰为 $6:5$，与 12 像和 10 像一致。孤立偶环上的源编号每两步加 8，在模 30 中周期为 15。这个核对也说明为何在实际余图上使用路径比在全部合法方向上找到路径更强。

### 立方区间的一处更正

首版[立方常数稿](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/3aafb5bdf28d62e597892eff96509c83c35f427c/octagon/flow/立方常数.md)的二阶导数式漏写外因子 $t$。本版按[修订稿](octagon/flow/立方常数.md)复核。由 $G=\arccos(A_0+t\cos\phi)$ 得 $\sin G\,G'=t\sin\phi$，再微分、乘以 $\sin^2G$ 并代入 $\cos G$ 即有

```math
\sin^3G\,G''=t\big((1-A_0^2-t^2)\cos\phi-A_0t(1+\cos^2\phi)\big).
```

该处 $t$ 是固定正数，不影响所用符号和一致界。一般的立方范围与[显式大边数区间](decidability/大边数的无条件区间.md)有不同下限，均未用于小题表填格。

## 七边形的三种核查

- **Lean。** 在单独的工程副本中复用依赖缓存，编译本项目源文件。Lean 4.37.1，Mathlib 版本见 [lakefile.toml](heptagon5/formal/lakefile.toml)。79 个 `Hepta/` 模块通过构建。[Audit.lean](heptagon5/formal/Audit.lean) 的 62 条声明都只报告 `propext`、`Classical.choice`、`Quot.sound`。已包括 [RankTheorem](heptagon5/formal/Hepta/RankTheorem.lean) 的条件核维数界。命题范围见[专题说明](heptagon5/README.md)。
- **旋转伙伴。** [重算](audit/rotation.txt)覆盖 84 组角度、1,032 个方程组。78 个非零方向中，36 个会给出反射伙伴，在假设无反射伙伴时排除。若不作此假设，可用[定理 14](oddsmall/m42.zh.md)，它不依赖定理 R。其余 42 个方向做尺度检验，报告零失败。还须审阅从任意放置到离散列表的推导。
- **共同归约和反射伙伴。** [重算 18 项](audit/reflection.txt)时给 C++ 程序启用未定义行为检测。21 份日志及中间表与项目存档逐字节相同。[全部日志检查](audit/archived.txt)另核对了定理 19 的两个定向、128 个角带、298,344,016 个末端盒，存档报告零未决。本次用[独立调度脚本](audit/offset_sample.py)对两个定向各重算编号 0、16、32 的整带，[6,604,029 个末端盒的六行汇总](audit/offset.txt)逐行相同。其余 122 带仅查既有记录。抽查使用同一数学验证器，不排除共有的代码错误。

以下为完整重放路径。准备 Lean、锁定的 Mathlib、[Python 依赖](oddsmall/requirements.txt)和支持有符号 128 位整数的 C++17 编译器。此处的 `new-logs` 应使用新目录，重建所有角带耗时很长。

```sh
(cd heptagon5/formal && lake build && lake env lean Audit.lean)
python3 -B seven/verify.py
python3 -B oddsmall/replay.py --check-logs oddsmall/certificates
python3 -B oddsmall/replay.py --quick --ubsan --save new-logs
python3 -B recheck_offset.py -j 2 --save new-logs
python3 -B oddsmall/replay.py --check-logs new-logs
```

`--quick` 只跳过 `offset`。只想复查本次六带样本时用 `python3 -B audit/offset_sample.py`。`--check-logs` 只检查格式与计数。不同环境的分支顺序或盒数可能变化，仍须逐个确认排除条件和零未决。

## 三角形与其他分支

**正三角形七等分。** [完整命令](triangle7/交接.md)需要 C++17、python-flint、NumPy、python-sat 和 z3-solver。本次执行 [verify.sh](triangle7/verify.sh)、`actual_certificate.py`、`projected_certificate.py`、`reflect3/rank.py`，以及相邻工程中的 `terminal.py`、`finite7`、`limit7` 和 `angular`。重建的 `finite7/types.txt` 与存档一致。日志分别见[主脚本](audit/tri-direct.txt)和[其余步骤](audit/tri-extra.txt)。

对 [mixed.md](triangle7/mixed.md) 先做[全量目录检查与固定抽样](audit/tri-sample.txt)，随后用[并行调度](audit/triangle_all.py)调用原核验器逐一重放全部 2,366 型。每类都按编码与枚举结果配对，逐条检查 SAT 冲突，再由 Z3 验证剩余线性条件不可行。共 175,207 个测试点、10,435 项条件等式、153,648 条局部冲突，[全部通过](audit/tri-all.txt)。其余 343 型另需几何论证。此分支假设所有相对运动保留母图三条边的无向方向集合。对任意转角的另一个结论要求全部放置保向。两者合起来仍不覆盖任意反射放置。

```sh
python3 -B audit/triangle_sample.py
python3 -B audit/triangle_all.py -j 2
python3 -B five/audit.py
python3 -B verify.py families
python3 -B verify.py restrictions
```

其余复算包括[构造族 6 项](audit/families.txt)、[受限模型 16 项](audit/restrictions.txt)，以及[四项探索程序](audit/candidates.txt)。探索程序依次为 `hexagon/candidate_routes.py`、`odd8/paired22/routes.py`、`odd8/work2m/orbit_exact.py` 和 `even6/c28/proof/routes.py`。它们只能检查部分路径或障碍，不据此判定原题。[首版汇总](audit/verification.txt)与[首版四项权重记录](audit/flows.txt)仅留作历史对照。

## 判定程序与大数例子

```sh
python3 -B decidability/verify.py --cxx c++ --z3 z3
python3 -B decidability/generic.py --demo
python3 -B decidability/generic.py --rate-demo
```

[验证入口](decidability/verify.py)附加 `--cxx` 与 `--z3` 后才会检查相应覆盖树和实闭域测试。这里实际运行了 130,743 组算术归约、700 个窗口样例、160,123,892 个五份顶点覆盖搜索节点、18 个求解器测试和 15 个端点测试等。五份顶点计算针对相应的必要条件，不能单靠它排除一般五等分。程序中缩小常数的测试只核对算术分支，不把小常数代入几何定理。

[隐含因子判据](decidability/每条对角线的例外上界.md)的关键是一侧检验。若 $p\mid n$ 且 $p>k/4$ 是素数，取 $r=n/p$，则 $rk<4n$，所以必须检查到该商。程序只在能确认每个候选商为合数时采用这个充分条件，未能确认的商不会变成否定答案。由 $kL\ge n+k$ 得候选 $r<4L$。沿固定 $N=n+k$ 计数时，素数候选落在 $(N/(r+4),N/r]$。文中对 $r\ge5$ 得到的上界含 $(1+\log r)/r^2$，其和收敛。这些是对整数判据和计数步骤的核查，完整几何充分性仍依赖[区间定理](decidability/大边数的无条件区间.md)等正文。

## 数据、阅读器和版本

- [题表复核](baseline/README.md)从固定 SVG 重新解析的 840 行与 `initial.csv` 逐字节相同。`python3 -B 整理/index.py` 会重建目录、题表和待解清单。`node 整理/check.cjs` 检查数据逻辑。`python3 -B 整理/check_pdf.py` 用 pypdf 核对[八页导读](output/pdf/正多边形等分研究导读.pdf)的 8 枚书签、75 个内部链接及 3 个外部链接。
- 本版用离线浏览器在 1280 和 390 像素宽度检查 843 条记录的入口数量、选题、键盘换题、论坛标注和两张交互图的显示、选择与对齐。直接在 GitHub 打开 HTML 会看到源代码，请下载解压后使用。
- [七边形合订稿](output/pdf/正七边形的全等五分.pdf)的相对路径按原专题目录书写。公开版用 `heptagon5/formal` 代替 `formal`，`oddsmall/certificates` 代替该专题的 `logs`，具体以本页命令为准。保留证明、核验器、必要材料和部分研究断点，不打包开发环境及可再生的大型搜索缓存。
- 在导出目录内运行 `shasum -a 256 -c SHA256SUMS` 校验清单列出的文件。清单自身由 Git 提交标识。版本比对另见[在先工作](PRIOR-ART.md)。
