# 如何复核这批手稿

各专题记录沿用原运行日期，发布时做的对读详见[复核说明](../VERIFICATION.md)。

## 12 月 31 日增补

新增 [Poly 与片数](../formal/README.md)、[整数化](../integerization/README.md)和[两阶费用勘误](../families/勘误.md)。[二十三边形](二十三边形/README.md)和[二十九边形](二十九边形/README.md)的各支均有排除记录。可在根目录运行 `python3 -B audit/prime31.py` 核对分带、接触集合和阶段衔接。各题的全量几何重算另见分支命令。两个初稿仍待审。

## 先区分三种检查

1. **目录和日志核对。** 对照题号、核验文件是否齐全、角带是否连续、程序有没有报告未决、CSV 能否从原始记录恢复。这只能说明文件自洽。
2. **重算有限部分。** 用坐标、精确权重、局部路径或整数区间程序重新检查。浮点数可用于选择试探点，最终判定以各篇的严格检查为准。
3. **审阅数学论证。** 还要核对模型、完整分情况、区间误差估计、一般引理、各实例是否满足相应假设。以下运行记录没有替代独立的数学审阅，也没有对全部论证作形式化验证。

## 正面结果

[证明清单](../baseline/proofs.csv)有 35 个互不重复的题号，33 个在[起始表](../baseline/initial.csv)中为未定，2 个超出其范围。在根目录用 Python 3.10 以上标准库，保留断言，避免使用优化参数或设置 PYTHONOPTIMIZE。

全量复算前按[五项新增证明的复算说明](续研/README.md)恢复权重网格。列目录和早期题号不需要下载。

~~~sh
python3 -B 复核.py --list
python3 -B 复核.py 10,14 12,14
python3 -B 复核.py
~~~

[两套坐标](坐标.log)可直接核对所有有向边界。[原 30 项日志](正面30项.log)和[新增五项复算](续研/README.md)分别记录两批有限检查。全量脚本逐题在其目录调用清单所列文件，任一程序非零退出都会中止。若只需要某一项，在命令后附上半角逗号分隔的题号，例如 <code>python3 -B 复核.py 30,16</code>。

33 个存在性论证还应对照[共同引理](../families/README.md)。两项表外题没有单独的路径程序。$(9,24),(15,40),(21,56)$ 的权重程序会打印四项预期的剩余端点量，并断言它们恰为手稿中目标外框和内孔的有向端点记录。

## 正七边形五等分

**现行 Lean 主证明。** 见[20 页图文版](../output/pdf/正七边形全等五分不可行的形式化证明.pdf)，第 3 页陈述适用范围，第 16 页给出正反数值样例，第 18 至 20 页说明依赖和复核。[84 页详解](../output/pdf/正七边形全等五分的证明详解.pdf)给出数学推导、角型表和指向源码的引用，第 78 至 80 页逐项复算第 6 号角带的实例。单题工程内的 `Hepta.not_five : ¬ Hepta.Five 7` 只使用 `propext`、`Classical.choice` 和 `Quot.sound`。母图可以作任意相似变换。原型由非空有限族有内部的闭凸多边形组成，允许不连通、孔洞及反射。每一份作为整体移动。

现有[重放记录](../heptagon5/checkpoint/replay/README.md)覆盖基础归约和全部 22 个角带。顶层使用已有导入，拼接蕴含式另行检验。执行 `python3 -B checkpoint/replay/check_record.py` 可在七边形工程内对读[归档证据](../heptagon5/checkpoint/replay/verified.log)。

从本仓库的 [heptagon5](../heptagon5/) 目录运行下列命令。使用固定工具链 Lean 4.37.1，已有相符缓存时可略过获取依赖的步骤。详细复核见该目录的 `核验记录.md` 及 `checkpoint/replay/README.md`。本仓库含主证明的[完整工程](../heptagon5/formal/)。

~~~sh
cd formal
export LEAN_NUM_THREADS=1
lake exe cache get
lake build Hepta
lake env lean GoalCheck.lean
lake env lean Audit.lean
~~~

**早期程序复算。** 下列命令属于较早的计算机辅助证明。主定理另由内核验证的整数证书闭合，重建 Lean 证明无需重跑这些程序。

* [分支总表](../oddsmall/分支总表.md)及[审阅要点](../seven/审阅.md)写明两支的衔接。安装依赖时按 [requirements.txt](../oddsmall/requirements.txt)，C++17 编译器需支持有符号 128 位整数。若库内部有线程池，可在运行前把 OPENBLAS_NUM_THREADS、OMP_NUM_THREADS 和 VECLIB_MAXIMUM_THREADS 均设为 1。
* [旋转伙伴复算](七边形/旋转.log)结尾为 <code>lines=42 failures=0</code>，随后给出整支通过标记。
* [反射伙伴快速重放](七边形/反射快速重放.log)对共同归约与反射分支的 18 项检查重新计算，C++ 程序启用未定义行为检查。保存的[18 份输出与 3 份中间表](七边形/快速重放明细/)均与同名存档逐字节相同。
* [存档检查](七边形/存档检查.log)核对 [certificates](../oddsmall/certificates/) 内项目的日志。完整计算时，[六阶实位移](../oddsmall/offset.zh.md)的 128 个角带合计 298,344,016 个末端盒均报告零未决。收尾复算的快速模式跳过这一项。若要重放该项，单独运行下面最后一条命令，或去掉第三条的 <code>--quick</code>。
* 单次检查的输出应按[分支说明](../oddsmall/README.md)判断。新建证书的顺序、耗时和叶数可能因试探顺序变化，不宜直接逐字比较时间字段。

~~~sh
python3 -B oddsmall/replay.py --check-logs oddsmall/certificates
python3 -B seven/verify.py
python3 -B oddsmall/replay.py --quick --ubsan
python3 -B oddsmall/replay.py --only offset
~~~

## 五等分的共同检验与十一、十三边形

[五等分索引](../five/README.md)给出各结论的假设，完整重放入口依次为[旋转伙伴](../five/旋转伙伴.md)、[三阶分组](../five/h3/证明.md)、[六阶实位移](../five/offset/证明.md)与[十一边形的正中心混合型](../five/mixed/证明.md)。这里的三阶和六阶都是对指定放置的限制，不能当作一般反证。

~~~sh
python3 -B five/audit.py
~~~

[核对结果](五等分.log)包括 [cover.tsv](../five/cover.tsv) 的 212 组区间是否连续，三阶指定分组在 11、13、17、19 边时的 64 个角带，以及六阶指定分组在 11、13 边时两种定向合计 256 个角带的日志结构。十九边形的[两个短例](../five/h3/logs/19-samples.txt)还可用 [samples.cpp](../five/h3/samples.cpp) 单独重算。

正十一边形的[重算记录](十一边形/README.md)覆盖前置检验、正中心的十个顶点组和末两组的 1,548 条记录。前篇在两组返回 1，表示输出尚待处理的域。原[参数域 CSV](../five/mixed/未决区域.csv)保留作中间数据。轻量检查重新生成这张表，逐行核对两份日志和[末两组核验表](../five/positive/logs/trace.tsv)，并检查 11 个整数角邻域的记录。两组经后续检验均无余域。另有[逐项复核](../five/review/严谨复核.md)、[代数复核](../five/review/代数复核.md)和[计算复核](../five/review/计算复核.md)。在项目根目录运行 <code>python3 -I -S -B five/review/replay.py</code> 可重算附加的纯 Python 检查。

正十三边形的[复算记录](十三边形/README.md)对应[定理 41](../five/十三边形.md)。先用[全链入口](../five/replay13.py)从头复算，再按[复核说明](../five/thirteen/复核说明.md)分别核对角度与秩表、三种分割树和混合型的逐轮未决记录。数学归约与几何不等式仍需独立审阅。

## 正十七边形五等分

[反证稿](../five/十七边形.md)已通过[项目内独立复核](十七边形/独立复核/README.md)。[复算记录](十七边形/README.md)给出原始运行、重放入口和[对照网格](十七边形/grid/README.md)的 382 条余项。另见[本次复算与局部方程检验](../VERIFICATION.md)。

## 十九边形与一般素数边

[十九边形初稿](../five/十九边形.md)有[整链记录](十九边形/README.md)，待独立复核。[旋转伙伴](旋转伙伴/README.md)和[保向非等差](素数边/README.md)仅排除指定分支。另见[二十三边形](二十三边形/README.md)和[二十九边形](二十九边形/README.md)。

## 其他专题

* [九边形五分](../five/nine/复核.md)、[三角形七分、五边形和七边形六分、八边形十分](续研/README.md)都仍未解。
* [无穷族扩展](../families/扩展/README.md)附分项检验和外部依赖。

* 一般引理的校订涉及[立方上界](../families/立方上界.md)和[立方常数](../octagon/flow/立方常数.md)。对 $G=\arccos(A+t\cos\phi)$，两篇都已在 $\sin^3G\,G''$ 的右端补回公因子 $t$。可由 $\sin G\,G'=t\sin\phi$ 再求导核对。这里 $t$ 固定且为正，导数符号和一致有界性不受影响。
* 正三角形的[七等分交接](../triangle7/交接.md)、[反射情形与倍数构造](../triangle_more/README.md)应配套复核。对所有相对运动都保持三边无向方向集合的放置，[局部检验](../triangle7/mixed.md)的 2,366 个分型已经全部重放，涉及 175,207 个测试点、10,435 项条件相等关系和 153,648 条局部冲突。另有 343 型用几何论证排除。偏转镜轴的情形超出这一检验的范围。反射情形无三阶旋转时的[计算日志](../triangle_more/trials/reflect/verify.log)只覆盖相应分类。
* [正五边形六等分](../pent6/README.md)与[其他奇数边形](../pent6/续研/README.md)保留多类局部检查。部分长计算只保留原始记录，收尾时没有全部重跑。
* [正八边形](../octagon/README.md)、[正六边形与折带](../hexagon/README.md)、[其他偶数边形](../even6/README.md)、[环带和双环](../odd8/README.md)均给出各自的运行环境和复核范围。
* [候选残差](候选残差.log)只检查两组近似权重。两组均有负权，不能视为严格正实流。它们未列入正面结果。

收尾使用的解释器和编译器版本见[本机环境](环境.txt)。资料包校验与逐题索引测试见[整理说明](../整理/README.md)。
