# 发布复核与重放指南

[首页](README.md) · [逐题证明](证明目录.md) · [结果导读](RESULTS.md) · [原创性对照](PRIOR-ART.md) · [校验清单](SHA256SUMS)

## 2026 年 12 月 31 日发布复核

本次以上次发布 [ac8c6c5](https://github.com/yingqi-z20/congruent-polygon-dissections/tree/ac8c6c5121e1be2c278d9aa60949a3a6766f2dcf) 为基准，收录北京时间 13:55 选定的研究进展，另补入 14:43 取得的双端半圈小角稿及其后完成的全链日志、15:05 取得的九边形 24 等分与保向族复核包。下表按证据种类列出结论。后文带日期的旧记录保留当时状态。

| 内容 | 本次实际检查 | 仍需审阅 |
|---|---|---|
| [正九边形 24 等分与保向族](existence/README.md) | 对照命题与构建摘要，重建全部 292 份证书数据，另外检查端点编号和选定模块。完整的 Linux 重编和逐模块重放来自工程归档 | 证明存在性，未给出九边形原型的全部顶点，也未判定能否免去反射 |
| [整数化引理 E](integerization/README.md)与[精确配平](integerization/证明说明.md) | Lean 编译、命题和公理检查、主库全依赖重放、兼容层检查 | 各具体题目的输入、强制边处理和可测流转有限分片等应用论证 |
| [正多边形几何](formal/README.md)、[原型片数](formal/TrianglePieces/README.md) | 重建形式化库，复核声明和证书，两组十四等分又用原坐标程序复算 | 受限模型的结论只在表列条件下适用 |
| [正二十三](five/二十三边形.md)、[正二十九](five/二十九边形.md)边形五分 | 重建接触集合，核对各轮记录并从倒数第二轮的结果复算末轮，两题均无遗留方向带 | 均为初稿。共同归约、程序实现和中间轮次尚未全部独立重证，仍与十九边形一起列为待解 |
| [无穷族勘误](families/勘误.md) | 发现两阶费用少计和四处保向缺口，补证、重算、形式核对区间衔接 | 四条几何输入和等阶论证仍为研究稿 |
| [素数边](five/prime/README.md)、[三角形七分](triangle7/general/README.md) | 分支检验及抽查，详见下文 | 均未解决一般问题 |

### Lean 核验和边界

在 Lean 4.37.1、Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` 下，从独立的源码目录构建。Lake 的本地包配置指向锁定的依赖检出，复用通用依赖的构建缓存。构建输入与公开源码逐字节核对。下列声明数包含内部声明。公理审计只允许 `propext`、`Classical.choice`、`Quot.sound`。全依赖重放用 `leanchecker --fresh` 在全新的内核环境核验导入闭包。单模块重放使用其已有导入。

* **[Rounding](audit/31/rounding.log)** 核对 243 个文件和 9 个依赖版本，构建 216 个模块，以警告作错误逐一重编主库和 18 个兼容依赖。主库 3,145 项声明，其中 2,161 项定理。`Audit.lean`、`GoalCheck.lean`、`GridCheck.lean` 与 `compat/Poly.lean` 均通过。`Rounding` 完整重放通过，兼容层另行编译。[lemma_E_local](integerization/Rounding/Observation.lean)在一致的几何、流和标号等假设下给出有限规则的存在性。[exact_parent](integerization/Rounding/Parent.lean)需要给出两层数据和实际拼合。从该一般定理本身得不到特定题目的顶点坐标。
* **[Existence](existence/README.md)** 按[欧氏平面定义](heptagon5/formal/Hepta/Basic.lean)检查 [Audit](existence/Audit.lean) 的展开式。九边形定理没有外加假设。[主文件](existence/Existence/Nine.lean)把已验证的权表、路径和配对一起传入 `assemble`，得出 `Poly.Admits 9 24`。[保向整除定理](existence/Existence/Direct.lean)对 $n\ge3,k>0$，若 $k\mid n$，或者 $n$ 为偶数且 $n\mid 2k$，则可全程保向。归档内的 [Linux 日志](existence/verification/linux.log)给出 664 个模块的干净构建、7,745 个声明的审计及逐模块内核重放。核对了公开版、归档和解压后 671 个输入的同一清单摘要。该工程的逐模块重放使用已有导入。在 macOS 上另行[抽取 71 个模块](audit/subset31.py)重编，复用本轮的依赖构建，包括保向族、组装、配对、下降与路径、权重推理和三种数据各首尾两块。[附加检查](audit/31/nine-lean.log)含保向定理的展开式与所导入声明的公理审计。这次抽查没有重编其余分块或九边形最终定理，完整证明的构建及重放以 Linux 日志为据。
* **[九边形证书](audit/31/nine-data.log)** 用[原始程序](odd8/nine24/verify.py)复算 10,522 个胞腔及 121,703 个正权，复核换层、平移和 30 个下降区域。重新生成 292 个文件，共 9,892,658 字节，逐字节相同。[另写的检查程序](audit/nonagon31.py)复用原稿的切室和分圆整数运算，不调用新生成器。它解码两张 Lean 表核对各胞腔顶点、边方向和权重，检验全部 67,693 个零项的几何证书，读回 223 个分块中的 23 位编号。源侧 72,478 条、目标侧 838,684 条，按胞腔、边、位移和端点逐个核对，无重复或遗漏。[结果](audit/31/nonagon31.txt)仅说明记录清单齐全，消去和存在性由 Lean 证明。其余 30 项表内和两项表外的配平应用仍待逐题验证。
* **[Poly](audit/31/poly.log)** 核对 644 个文件，从头构建 596 个 Poly 和 35 个 Hepta 模块，分别有 13,770 和 759 项声明。`Audit.lean`、`GoalCheck.lean` 和 23 段文稿示例通过。含平移类下界增补的 `Poly` 及全部导入已通过本轮空环境重放。 核对两组棋盘与 188 项拼图数据，重建 27 份坐标模块、26 组双线性证书和两张八边形整数表。十、十二边形各十四等分的 Lean 构造每份分别使用 1,039 和 1,020 个三角形。[原始多边形表示](audit/31/coords.log)的有向边端点计数亦全部抵消。旧版 Linux 记录及[外部工程对照](formal/核验记录.md)单独保留，本次没有复跑外部工程。
* **[TrianglePieces](audit/31/pieces.log)** 另编译 15 个证明模块，运行 [Check.lean](formal/TrianglePieces/Check.lean)并逐模块重放。公理检查覆盖其导入的 93 个 Poly 和 20 个 Hepta 模块。该入口未做全依赖空环境重放。[定理](formal/TrianglePieces/Statement.lean)对一般情形给下界，最小值公式以 $k\mid2n$ 为前提。所数的是一份原型内的非退化闭三角形个数。
* [Direct](audit/31/Direct.log) 和 [Skel](audit/31/Skel.log) 在两库的联合搜索路径下单独编译。前者处理保向谓词，后者保留证书、周期覆盖、有界路径和母图几何等假设。[衔接说明](families/形式化评估/README.md)区分已证的通用部分与实例输入。
* **七边形五分**只核查原有文件、声明和重放记录。上述 35 个 Hepta 模块只提供通用依赖。[Palomar 工作流](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/52539934382)已结束，比较步骤超时，未取得平台认证。七边形 Lean 主定理见[原有核验记录](heptagon5/核验记录.md)。

在完整仓库的根目录运行下列命令。首次构建的依赖准备见 [Poly](formal/核验记录.md) 与 [Rounding](integerization/核验记录.md)。`--fresh` 可能占用较多时间和内存。只核对文件及生成器可分别改用 `--data-only` 和 `--sources-only --poly`。

~~~sh
python3 -B formal/tools/verify.py --examples --fresh
(cd formal && bash TrianglePieces/verify.sh)
python3 -B integerization/tools/verify.py --strict --poly --fresh -j 3
(cd formal && lake env lean -j1 -DwarningAsError=true ../audit/Intervals.lean)
python3 -B 复核.py 10,14 12,14 9,24
python3 -B audit/nonagon31.py
(cd existence && lake exe cache get)
(cd existence && lake env python3 -B ../audit/subset31.py)
(cd existence && lake env python3 -B tools/verify.py -j 1 --replay)
~~~

[打包程序](audit/pack31.py)调用三个工程各自的打包工具，另附许可、来源说明和片数模块。新发布的 `poly-lean.zip` 共 748 项，`integerization-lean.zip` 共 256 项，`existence-lean.zip` 共 731 项，解压后重查清单、导入集合及几何证书均通过。下载后在附件目录运行 `shasum -a 256 -c SHA256SUMS`，另可对照[仓库内的附件摘要](audit/release31.sha256)。仓库根目录的同名文件校验整个源码树。旧工程中的 ZIP 摘要只对应当时的原始归档。

### 费用错误和保向补证

第 4 轮有 112 个边位，旧稿按 48 个计费。把尾项括号内的首项系数从 4 改为 8，原有参数在 32768 下不再全部满足严格小于 $99/100$ 的充分条件。保留原区间、参数和权重，改为 42500 后，[核验程序](families/扩展/任意两阶/check.py)与[有理递推](audit/tail_check.py)均通过。后者独立计算尾项，几何常量及其余费用仍用原实现。

| 核验 | 32768 下失败 | 42500 下失败 | 新最大费用比约值 |
|---|---:|---:|---:|
| 联合表 | 16 / 59 | 0 / 59 | 0.982064493 |
| 正向圆盘表 | 13 / 55 | 0 / 55 | 0.984991078 |

[尾项对照](audit/tail31.txt) · [长、短区间复算](audit/fees31.txt) · [三倍与六倍、多层圆环](audit/31/families.log) · [Lean 衔接审计](audit/31/interval.log)

[Intervals.lean](audit/Intervals.lean)的 `route` 无条件证明满足新端点的参数落入四组范围之一，`assemble` 将四项相应的几何命题列作前提。没有证明门槛最优。旧稿的另一问题是中心半扇区按奇数个合并时，两种朝向可能互为镜像。[等阶补证](families/勘误.md)对四处需要保向的应用分别列出参数，使用已有有号关系的等阶特例。仍须审阅实流、局部改片和读出，不把这部分标作 Lean 证明。

~~~sh
python3 -B audit/tail_check.py
python3 -B families/扩展/任意两阶/check.py --old
python3 -B families/扩展/任意两阶/long_check.py
python3 -B families/扩展/三倍与六倍/check.py
python3 -B families/扩展/多层圆环/check.py
~~~

### 两个五分初稿怎样复查

[独立核对程序](audit/prime31.py)不导入原搜索程序。用有理端点检查三阶、六阶和等差角带，按相对阶的既约剩余类模正负重建参数组。按手稿的端点与可选接触条件重新枚举顶点集，再比对原始分组、记录摘要、角域坐标、方向带及每轮输入输出。以下是[核对结果](audit/prime31.txt)，记录数量不能证明所用必要条件完整。

| 正多边形 | 三阶 | 六阶实位移 | 等差角 | 混合型顶点集与分组 | 末轮输入 |
|---|---|---:|---|---|---|
| [二十三](复核记录/二十三边形/README.md) | 16 带 | 797 带 | 228 组、3,648 段 | 10,816 种、110 组 | 第 16 轮，300 条、402 段 |
| [二十九](复核记录/二十九边形/README.md) | 46 带和 61 带两套覆盖 | 768 带 | 369 组、5,933 个计算段和 1 个解析段 | 85,952 种，归并为 993 族、157 组 | 第 18 轮，110 条、154 段 |

* 两套二十九边形三阶记录均含原缺的末段。它们覆盖同一区间，不能把两者相加。等差角的解析段对应 $(h,s,\beta)=(75,31,0)$、$v\in[123/256,124/256]$。[分项检查](audit/31/proofs.log)还包括内点清单、两题常数、二十九边形的补充样例和积分段 $[141/256,142/256]$ 复算。样例原方法有一个未决，逐份加强检验完成该例。
* [二十三边形末轮](audit/31/end23.log)与[二十九边形末轮](audit/31/end29.log)均重新生成源码，启用 C++ 未定义行为检查，从提交的前一轮输出开始复算。各自末轮与存档相符，未决均为零。未从零重做此前的全部几何扫描。前序达到预算上限的项保留到后续细分。中断的日志和早期二十三边形有误的五维包含剪枝不作为通过依据。
* [角盒对照](audit/charts31.py)分别核对 19 组、37 个子情形和 36 组、72 个子情形，按初始角域的有理顶点和方向端点独立检查[整段包含](audit/31/charts.txt)。二十九边形 154 段都在小平移角盒内，仍须原坐标检验处理较大的平移。二十三边形有 347 段满足全范围角盒条件，54 段只满足小平移条件。余下 1 段位于 $b-a=23/2$，方向范围为 $[698253,715759]/2^{20}$。禁用查表并略去切分时，这一段仍未决。按稿中 $24a=23$ 将其精确拆成两个相对开线段和点 $(23/24,299/24)$，保留整个方向范围，分别送入[不含角盒查表的原坐标程序](audit/fallback23.py)，[三次均零未决](audit/31/split.log)。这一步仍共享基础几何代码。

在根目录用 Python 3.10 以上版本，保留断言。两个末轮的命令使用 Bash 或 Zsh，需要 C++17 编译器和未占用的输出目录。`--fresh` 在这两份 Python 程序中表示对照刚重算的输出，与 Lean 的同名参数无关。

~~~sh
python3 -B audit/prime31.py
python3 -B audit/charts31.py
python3 -B audit/fallback23.py
python3 -B five/twentythree/derive.py tmp/src23
python3 -B five/twentythree/advance.py tmp/src23 --resume 复核记录/二十三边形/integrated/stage15.txt --out tmp/end23 --jobs 2
python3 -B five/twentythree/audit.py --fresh tmp/end23
python3 -B five/twentynine/derive.py tmp/src29
python3 -B five/twentynine/advance.py tmp/src29 --resume 复核记录/二十九边形/quarter/stage17.txt --out tmp/end29 --jobs 2
python3 -B five/twentynine/audit.py --complete --advance 复核记录/二十九边形/{mixed,filter,strong,joint,front,depth,images,angle,wind,span,conflict,ratio,fine,transfer,weight,quarter,charts} --fresh tmp/end29
~~~

### 一般分支与三角形七分

* [三阶和六阶](audit/31/limit.log)重算三阶六分之一界两种尺度各 8 带，六阶两域各 64 带及强化版各 128 带，均无未决。在相应分支和充分大素数的前提下，稿件分别给出 $|c|/|t|\le1/6-\delta$ 和 $\max(|e|,|t|)\ge(\sqrt2+\epsilon)|c|$，没有给出通用显式正差。[混合型固定边数下界](five/prime/mixed/固定边数下界.md)只对每个固定的 $p\ge31$ 给出依赖于 $p$ 的正下界。
* [分项核验](audit/31/general.log)包括 37,347 个窗口的整数与 Arb 复验、角差、六重根、迹和模二计算。合并到 $h=3198$ 的五组既有记录，用留下的 1,082 组参数重算 3,924 种模式及反射轴检验。未重跑生成这些输入的全部大规模搜索。
* [双端半圈](five/prime/mixed/半圈传播.md)额外要求两端都存在特定接触。[中区](audit/31/half-check.log)三层重算剩余 379、23、0 盒。[大角](audit/31/half-high.log)重建 8,504 个区域，保留 48 个达到预算的区域一并处理。792 行权重全部通过，末层零未决。中区和大角重算启动后，网格程序增加了小角所用的父盒过滤选项。用最终程序在不启用此选项时另核对[各层网格](audit/31/grids.log)。 [小角核验](audit/31/half-low.log)重新检查 16,201 行常规权重和 361 行高阶权重。对高阶表给出的 361 个盒，再按 $I=0,e=-1,\ h\le65536$ 重做相位检验，共 59,565 个节点，零预算中止。[全链日志](复核记录/素数边/半圈相位/小角.txt)的六层候选数与手稿相符，各层使用的权重组数与本次复算相符。本次发布检查没有从头重建小角各层的中间候选，完整命令见[分支记录](复核记录/素数边/README.md)。
* [正三角形七分](triangle7/general/README.md)的 3+2+2 必要条件适用于相对旋转群无限且不含半转时。位置定理还要求 $u/v$ 不是单位根且 $u,v,uv$ 均不是三次单位根。[复算](audit/31/triangle.log)运行七个检查程序，位置测试含 28,108 个指定频率样例。以 `T7_CHECK=1` 和未定义行为检查重新枚举 $m=3,9,15,21$ 的三种轴型，12 份分类与存档逐字节相符。未重跑全部更高阶普查。浮点恒等式测试、有限分类和实际可分性各有不同的证明范围。

### 题表和可重复性

[题表对照](baseline/README.md)说明 97 条外部待核可分记录及 1 条指回本项目的待核反证。固定基线及项目待解总数不变。[出处与代码对照](PRIOR-ART.md)记录检索版本和明确的源文件改编。复核日志中本地绝对路径以 `<work>`、`<examples>` 等代替。原始数学输入及分轮摘要不作这种替换。旧版的补充数据仍由[12 月 30 日附件](https://github.com/yingqi-z20/congruent-polygon-dissections/releases/tag/progress-2026-12-30)提供。

以下记录仅对应 12 月 30 日发布时的状态。关于连续区间下端的旧推导已由[勘误](families/勘误.md)替代。

## 2026 年 12 月 30 日发布复核（历史记录）

本轮以[上版](https://github.com/yingqi-z20/congruent-polygon-dissections/tree/20c253e6f6d43e15033f322436378116d00da147)为起点，素数边进展按[北京时间 00:38 的记录](five/prime/阶段记录.md)截取。以下区分本次实际重算、此前项目内审查与仍依赖的证明。两套程序使用共同的数学归约时，输出相符可以发现部分实现错误，不能确立归约的正确性。各项均未经外部同行评审。

| 状态变化 | 采用的证据 | 仍待核实 |
|---|---|---|
| 五个新可分题号 | 两套程序分别重建权重等式、调权和路径，详见[主核验](audit/progress-positive.log)与[交叉复算](复核记录/续研/交叉复算.log) | 整数化、对称匹配等通用引理与每题的几何适用条件。没有逐份输出坐标 |
| 十七边形五分从待核改列不可能性证明稿 | [项目内独立复核](five/seventeen/独立复核.md)、逐带对照及本次重放 | 实位移与混合型中间计算仍含抽查，未完整形式化 |
| 十九边形五分仍待核 | 整链记录、末轮重放、方向带重新分类及另写的局部方程 | 共同归约、极限和几何判据、全部搜索覆盖性。其余两类末轮检验未独立重写 |
| 九边形五分、二十三和二十九边形五分、三角形七分、五和七边形六分、八边形十分 | 新增必要条件、部分排除或逼近构造 | 均未获得一般解答 |

### 取得重放数据

[本轮附件](https://github.com/yingqi-z20/congruent-polygon-dissections/releases/tag/progress-2026-12-30)的三个 ZIP 分别为 [五个正例](https://github.com/yingqi-z20/congruent-polygon-dissections/releases/download/progress-2026-12-30/five-positive.zip)、[九边形五分](https://github.com/yingqi-z20/congruent-polygon-dissections/releases/download/progress-2026-12-30/nonagon-five.zip)和[八边形分支树](https://github.com/yingqi-z20/congruent-polygon-dissections/releases/download/progress-2026-12-30/octagon-ten-trees.zip)。前两包可单独使用，保留研究稿原排版和包内说明。八边形分支树配合本版源码使用。题表、日志核对和十九边形重放不需要补充包。

将所需文件下载到同一目录，在仓库根目录运行下列命令，按需修改文件路径。Python 请保留断言，编译器需支持 C++17 和 128 位整数。含求解器或代数库的步骤另见各分支的环境说明。

~~~sh
python3 -B audit/records.py
python3 -B audit/progress.py
python3 -B baseline/check.py baseline/initial.csv
python3 -B 复核.py --list
node 整理/check.cjs
shasum -a 256 -c SHA256SUMS

python3 -B audit/supplements.py nonagon-five.zip
python3 -B audit/supplements.py --install five-positive.zip octagon-ten-trees.zip
shasum -a 256 -c audit/supplemental-files.sha256
shasum -a 256 -c 复核记录/续研/SHA256SUMS.txt
~~~

[恢复程序](audit/supplements.py)先比对[归档摘要](audit/progress-20261230.sha256)，再核验包内文件。只需要一个主题时可只给一个包。实际写入限于五份权重网格和 117 份分支树，遇到内容不同的已有文件即停止。发布前已从空目录恢复全部 122 份数据并逐一对照[文件清单](audit/supplemental-files.sha256)。仓库总清单独立于补充数据，另有[282 项专题清单](复核记录/续研/SHA256SUMS.txt)按公开版文稿和恢复后的数据核对。

### 五项存在性证明

~~~sh
python3 -B 复核.py 10,16 10,18 10,28 15,16 30,26
python3 -B hexagon/crosscheck/check.py
~~~

逐题对应的凸室数为 927,973、629,283、1,681,907、574,363、3,278,205。主程序以整数算术核对源、合法域、目标三个指示函数等式，各题的三类未抵消记录均为零。[第二套程序](hexagon/crosscheck/README.md)以分圆幂基另算，重新分组扣权，并加密路径网格。本次合并标准输出和错误输出后，与[存档](复核记录/续研/交叉复算.log)逐字节一致。五个题号均重跑，旧版 30 个正例只核对目录与状态。

重点查了[闭走修正](hexagon/闭走调权.md)与[三十边形的收尾步骤](hexagon/thirty26/证明.md)。每项非正权的首步增加 $1-w$，逆走相应扣权。闭走各顶点的流量差保持不变，展开群像时按边号归并重复扣款。两例共 126,031 条闭走、1,003,942 步。检查全部逆走不碰低权室，并比较两种扣权上界。以下均为公分母 1,152,000,000,000,000 下的分子。

| 题号 | 初始非正项 | 高权室下界 | 主程序扣权上界 | 交叉程序扣权上界 | 用较大上界得到的余量 |
|---|---:|---:|---:|---:|---:|
| $(15,16)$ | 2,571 | 20,736,000,000,001 | 9,485,313,420,482 | 2,380,122,808,997 | 11,250,686,579,519 |
| $(30,26)$ | 123,460 | 27,648,000,000,001 | 27,642,401,730,230 | 27,632,399,922,838 | 5,598,269,771 |

由[配平判据](families/精确配平判据.md)和[整数化](families/整数化.md)得到一般位置的等变匹配后，有限个二维开室取闭包覆盖全部母图，因为闭并包含稠密的一般点集。若两份内部相交，开交集含一般点，违反唯一匹配。本次检查了这条应用路径，未重新证明全部通用引理。

### 十七边形

[独立复核记录](复核记录/十七边形/独立复核/README.md)包含另一次等差角全量计算、六阶实位移 192 带中 32 带的重算，以及混合型中间轮次的分层抽查。早期 [PDF](output/pdf/正十七边形的全等五分-初稿.pdf)记录的是改列前的状态，现以[主稿](five/十七边形.md)和[复核稿](five/seventeen/独立复核.md)为准。

本次复查了字符、秩、旋转、顶点分类、[带号覆盖](复核记录/十七边形/独立复核/coverage.txt)和混合末段的 3,272 条记录。局部程序的两个正对照均可满足，另有 [28 组矛盾](audit/progress-17-smt.txt)。此前[另一套检验](audit/seventeen_smt.py)有 27 组，检验范围不等同，数目不相加。

等差角两次计算的 1,952 条记录有 1,949 条完全相同。三带 $(27,4,0,0),(30,7,1,0),(42,5,1,0)$ 改为更早尝试方向判据，导致树大小大幅改变。[本次另行读树](audit/progress-17-trees.txt)覆盖这三带及另七带，合计 1,098,737 个叶盒和 35,111,142 项严格检验。三个有差异的带分别得到 29,106、107,534、104,043 个叶盒，与第二轮相同。没有在本次发布环节再次从零生成全部 1,952 棵树。

### 十九边形

[专题记录](复核记录/十九边形/README.md)的三阶分组、六阶实位移、等差角分别有 16、384、2,496 带。核对记录所列的 38,503,403、674,604,919、426,598,505 个叶盒及混合型逐轮摘要，重跑角度常数、标签与行走检验。混合型第 0 至 11 轮依据项目[整链复算日志](复核记录/十九边形/整链复算.log)核对，本次没有再进行全链搜索。

~~~sh
python3 -B five/nineteen/audit.py
python3 -B five/nineteen/finish.py 复核记录/十九边形/drift/stage11.txt --jobs 3
python3 -B audit/progress.py
python3 -B audit/nineteen_smt.py
~~~

末轮启用未定义行为检查，[输出](audit/progress-19-final.txt)与两种编译器的归档相同。第十一轮文件有 435 条相对开角域记录、617 个闭方向带。另写的[有理数分类](audit/progress.py)用顶点平均值判定相对内部的严格条件，再核对同一整周平移能否包含方向带两端。对每带只取第一项适用判据。部分行需分组，故下表行段数之和为 445。

| [末轮判据](five/nineteen/末轮.md) | 行段 | 方向带 | 发布时的检查 |
|---|---:|---:|---|
| 整数权重 | 108 | 206 | 原程序重放。另在局部格点直接列方程，绕开权重表 |
| 平移链 | 12 | 24 | 原程序重放。另检验起点、强制步与越界的 11 个条件 |
| 五维比值 | 216 | 278 | 原程序重放。另用有理系数和布尔变量重建六组投影 |
| 共同反射 | 96 | 96 | 重放轴向程序，核对两个顶点组及分带 |
| 内点补盖 | 13 | 13 | 重放补盖程序，核对四个顶点组及分带 |

[独立编码](audit/nineteen_smt.py)需安装 `z3-solver`。它不读原程序、权重表和搜索日志。先验证一个周期解，再检查三组整数角、十一组平移链和六组投影的矛盾。[运行记录](audit/nineteen-smt.txt)对应前 508 带适用的局部必要条件。投影使用 Machin 公式、Taylor 余项和百万分之一的独立有理误差界。原程序的六组投影中有 286 次单一来源的搜索预算到限，[实现](five/nineteen/tangent.cpp)保留可能性并继续其他检验。预算到限不算矛盾，最终各组 `open` 均为零。

默认重放只使用足以推出矛盾的来源。保留端点界和公共变量界，六组都取 $Y$，依表中次序分别另取角标 $(-8,8)$、空集、$(8)$、空集、$(-8,0,8)$、$(-8,8)$ 的 $X$ 来源。删去其他来源只会放宽限制，所以无解可以推出原系统无解。使用 Z3 的第 2 种线性算术求解器，[4.15.4](audit/nineteen-smt-4.txt) 和 [5.5.0](audit/nineteen-smt.txt) 分别重放，20 组均无解。加 `--all-sources` 可按初次编码使用所有十个来源和默认求解器。[5.5.0 的完整输出](audit/nineteen-smt-full.txt)也全部无解。4.15.4 初次全来源测试在第二组投影触及当时设定的 180 秒上限，返回未知。这次超时不作排除依据，现行脚本取消固定时限，遇到未知仍会报错。

这并未重新证明平移链能从任意几何反例启动、所有顶点都落在对应的参数域或前序归约无漏。共同反射及内点补盖的 109 带仍依赖原实现。因此 $(19,5)$ 保留在[未解清单](未解问题.md)中。

### 其他分支和无穷族

* **一般素数边。** 重新编译[旋转伙伴](five/prime/rotation/README.md)的大、小边数验证器。大表 6,873 个叶盒，小边数 98 个，补充树 84,174 棵。[另写的 Python 验证器](five/prime/rotation/alternate.py)从头重算的[合计](audit/progress-rotation.txt)与原四组分别求和一致，直接验证 122,316 项，补充叶盒 84,357 个。另核对[保向非等差角](five/prime/direct/全角域.md)的标准网格和筛法，标准网格 4,716 个外层区域，最终无未决。第二套网格读取已有记录。[混合型的 16 份复算](audit/progress-prime.txt)均与[存档](复核记录/素数边/README.md)逐字节相同。这些检查不包含[极限论证](five/prime/mixed/两角合并.md)的逐步形式化。两类统一排除均有明确分支前提。
* **二十三边形。** 核对三阶样例、等差角 3,648 带以及[第 0 至 11 阶段](复核记录/二十三边形/README.md)的衔接。第 11 阶段尚余 669 条记录、1,140 带，六阶实位移也未完成。未将后续任务计为结论。
* **二十九边形。** [三阶档案](复核记录/二十九边形/README.md)的 13 个大段、32 个细分段和 15 个末端小段合计覆盖前 255 个 $1/256$ 段。[核对程序](audit/progress.py)排除了编号重复并检查分项求和。重验局部证书，又用两种编译器开启未定义行为检查重算第 240 至 254 段。[GCC](audit/progress-29-gcc.txt)去掉计时后逐行匹配。[Clang](audit/progress-29-clang.txt)在 240、242 段的计数不同，两次均完成整个区间。检验器用浮点数提议候选，[整盒判定](five/prime/third_lattice.hpp)须通过整数条件，较小的试探盒成功不能直接结束父盒。两份汇总未记录每个候选，无法定位首次分歧。仍缺 $[255/256,1]$，也未从零复算早期所有大段。
* **九边形。** `python3 -B five/nine/replay.py logs basic core angles colors algebra transfer search` 的[八组结果](audit/progress-nine.txt)均通过。详见[环境与未重放部分](five/nine/复核.md)。密度趋于一留下有限性与精确覆盖问题。
* **其他具体题号。** 复算[三角形七分](triangle7/next/README.md)局部方程、[五边形六分](pent6/next/README.md)及[七边形六分](heptagon6/复核.md)的秩和角度检查，以及[八边形十分](octagon/ten/README.md)的若干附加结构。两列模型 117 种规范排列中 109 种有完整树，合计 27,749,948 个节点。其余 8 棵树有 8,053,656 个节点，仍有 2,741 个未定叶。[完整树](复核记录/续研/两列完整.log)与[未完成树](复核记录/续研/两列未定.log)分开核算。本次分组重放了全部 117 棵树，[逐树输出与原始计数核对](audit/progress-octagon.txt)一致。未定树只检查已完成部分。
* **无穷族（旧费用估计已撤回）。** 重跑[九个脚本](families/扩展/README.md)，[输出](audit/progress-families.txt)中三倍与六倍的最大费用比上界为 0.976914100。连续份数的接合使用 $\lceil\sqrt n\rceil\le32768$ 对 $n\le2^{30}$ 成立，且 $n\ge98304$ 时 $n+\lfloor n^2/700\rfloor\ge22n$，足以接上外部高段。后续三次项只在[两轨道模型](families/扩展/立方第三项/README.md)下给出上界。数值积分等诊断与有理数检验的用途不同，通用几何证明和[外部依赖](PRIOR-ART.md)未完整重证。

### 七边形和题表

七边形的总定理没有改变。本版只对照既有清单和重放证据，未重新编译 Lean。[Palomar 送审快照](https://github.com/yingqi-z20/congruent-polygon-dissections/tree/5b7b0d70c8bed9accc2fa10fe96648650fafbba4)另有把模型展开的声明。发布核查时[公开流程](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/52539934382)仍在运行，未计为通过认证。

[汇总输出](audit/progress-records.txt)包括固定基线、题表、档案和方向带核查。另以[固定的上游新版](PRIOR-ART.md)执行 `audit/progress.py --svg upstream.svg`。起始 542 个未定格现在分为 $2+31+1+3+505$。待解 505 格包括三项已有外部说明的题目。原表外另有两项可分和一项待解，查询页共 843 个入口。网页检查可遍历 27 个表内专项断点。

---

以下保留[上一版及更早的运行说明](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/20c253e6f6d43e15033f322436378116d00da147/VERIFICATION.md)。历史计数、初稿状态和旧命令对应当时的提交，当前状态以本页上半部为准。

## 2026 年 12 月 29 日续版

与[同日早版](https://github.com/yingqi-z20/congruent-polygon-dissections/tree/706a0e41fb699c7ae0c5bdb9d69d36f3089e98c6)相比，正七边形的总定理不变，现已补齐附加重放证据。**正十七边形有反证初稿，保留在未解清单。** 本轮未发现足以否定初稿的矛盾或漏项。大规模计算仍有部分依赖存档，几何归约和区间实现还须独立审阅。十一、十三边形沿用早版核查，未重新求解。

### 七边形的 22 个角带

[主定理](heptagon5/formal/Hepta/DualAll.lean)仍为 `Hepta.not_five : ¬ Hepta.Five 7`。[早版记录](heptagon5/checkpoint/replay/first-stage/)中已有 9 个角带的附加空环境重放。[本版清单](heptagon5/checkpoint/replay/linux/files.sha256)列出 65 个文件，其中早版 49 个文件逐字节相同。三种核验的范围如下。

1. [基础归约](heptagon5/checkpoint/replay/linux/freshOffGoal.log)和[全部 22 个角带](heptagon5/checkpoint/replay/README.md)各自从空环境重放。角带清单共有 1,639,534 个末端情形。
2. [顶层模块](heptagon5/checkpoint/replay/linux/replay/Hepta.DualAll.log)在已有导入的环境中重放。[抽象拼接](heptagon5/checkpoint/replay/linux/goal/clean-join.log)另将基础归约与 22 个分支替换为对应类型的参数，检查由这些前提推出总目标的蕴含式。各步都依赖 Lean 的内核。没有一次运行整库 `leanchecker --fresh Hepta` 的记录。
3. 本次发布逐项核对 4,511 项源码和配置、4,503 个模块的 22,515 项产物摘要记录以及上述各支证据。重做[证据检查](heptagon5/checkpoint/replay/check_record.py)所得输出与[存档](heptagon5/checkpoint/replay/verified.log)一致。针对错误陈述、依赖或记录的 27 个[反面测试](heptagon5/checkpoint/replay/test_evidence.py)通过。未重新编译或执行 Lean。详见[核验报告](heptagon5/核验记录.md)。

[本版附件](https://github.com/yingqi-z20/congruent-polygon-dissections/releases/tag/five-17-2026-12-29)中的 `lean-reviewed-20261228.zip` 保留打包时的目录说明，仓库另加公开链接。包内清单共 4,769 项，CRC 与逐文件摘要均通过检查。另附 `heptadecagon-five.zip`，可单独重放十七边形计算。将附件置于同一目录可运行 `shasum -a 256 -c SUPPLEMENTS.sha256`。仓库的 `SHA256SUMS` 单独覆盖所有已跟踪文件，清单自身除外。

### 十七边形的数学衔接

[初稿](five/十七边形.md)要求五个像都来自同一个有限闭多边形并，可反射、可有孔、可不连通。核查以[对称伙伴归约](oddsmall/orientation.zh.md)、[定理 P](five/旋转伙伴.md)、[定理 30](oddsmall/prime.zh.md)和[定理 33](oddsmall/direct11.zh.md)为起点。检查了这些结果在十七边形的使用条件，未从头重证全部共同引理。

- $\gcd(17,210)=1$ 且 $2\varphi(17)-17=15$。排除旋转伙伴后，定理 30 分成三阶、八个例外、六阶实位移和共同中心四类。六阶位移变量的初始盒含零。共同中心分支有 $q>34$，故模去 $h$ 次单位根的阶不可能整除 34。等差角才使用 $h<51$，保向与混合非等差角均另行处理。
- 在[混合型末段](five/seventeen/缩减.md)，$6\mid h$，而 $ha/17$ 与 $hb/17$ 模 6 同余于同一个单位。因而 $a,b$ 都非整数，$b=17/2$ 也不可能。$2a-b=0$ 会使两个单位中一个等于另一个的两倍，故平移步长非零。接近 $(4,8)$ 时步长绝对值至多 $3/1024$，第一次到达 $1/5$ 的阈值时不会跳过 $1/4$。这一步允许任意小的非零平移。
- 另核对了端点的投影组合、严格禁区和等号处理。沿用文稿的记号，$G\le 4$ 时从 $C_4 C_6>C_7$ 推出 $\pi_{\pm3}(v)>c$。较弱的 $G\le6$ 在指定矩形上用两端不同的下界。接触、完整内角和由一般点取极限得到的占用赋值各有前提，尤其需审阅[几何归约](five/seventeen/README.md)及[直线情形](five/seventeen/缩减.md)中从空隙到完整内角的推导。

### 逐项记录与实际重算

以[复算目录](复核记录/十七边形/README.md)中的记录为对照。下列四行可相加，其他分支的区间、角域和方向数均另计。[逐带核对](audit/seventeen_records.py)检查各带标识、重复、合计和未决标志。等差角的标识由 $h=9,12,\ldots,48$、$0<s<h/2$、$\gcd(h,s)=1$ 重新生成，仅在 $6\mid h$ 时增加反向情形，每组取 16 带。

| 分支 | 已核对记录的角带 | 存档末端盒 | 本次重新求解的角带 | 重算末端盒 |
|---|---:|---:|---:|---:|
| [三阶](复核记录/十七边形/fixed/h3.txt) | 16 | 5,800,966 | 16 | 5,800,966 |
| [等差角](复核记录/十七边形/ap/ap.txt) | 1,952 | 614,342,521 | 21 | 522,252 |
| [六阶实位移](复核记录/十七边形/offset/offset.txt)保向 | 64 | 80,420,519 | 1 | 41,011 |
| 六阶实位移反向 | 128 | 355,067,565 | 1 | 188,040 |
| **合计** | **2,160** | **1,055,631,571** | **39** | **6,552,269** |

[抽样程序](audit/seventeen_sample.py)取等差角每种阶和定向的步长 1、第 0 带，另取六阶两种定向的第 0 带，均启用未定义行为检测。[输出](audit/seventeen-sample.txt)与原记录一致，六阶比较时略去耗时。样本是确定选取的，未覆盖最大的一带 $(27,4,0,0)$，该带独占 315,644,437 个末端盒。

**六阶分类小计。** 64 条保向日志的 `made` 合计比印出的各类成功次数多 1,443。[求解器](five/offset/cover.cpp)的重心检验用 `add(...,1)` 增加 `hit` 和 `ok[1]`，未增加 `visits[1]`。输出分类时只显示 `visits[i]` 非零的项。抽样程序另以同一 `Solver::run` 直接读出首带 `ok[1]=44`、`visits[1]=0`，恰为 $603-410-97-52=44$。另外 63 带的归因依据代码和日志，未重取内部计数。末端盒数和未决数由独立计数器记录，均不从分类小计推算。

**其他分支。** 在 macOS 用 Python 3.12、python-flint 0.9.0、SymPy 1.14 和 Apple Clang 重算。保留[输出对照与 SHA-256](audit/seventeen-replay.txt)，`without cpu` 表示计算摘要前去掉行末的 ` cpu 数值` 并保留换行，其他项按原始字节比较。

- [代数部分](复核记录/十七边形/python/)的九个脚本和十七边形常数通过。重算[旋转伙伴](复核记录/十七边形/fixed/raw/rot.txt)的六个边数共 212 组、18,576 个区间。另核对十七边形 32 组、2,535 个区间均连续覆盖规定范围。
- [保向非等差型](复核记录/十七边形/direct/)从 6 组、16 种顶点集合重算至零。顶点集合、五轮逐组表、逐轮角域和汇总共 12 份文件逐字节相同。第 2 轮按集合将上轮 544 条展开为 1,088 条，故输出 591 条与上轮数量并不矛盾。
- [混合型](复核记录/十七边形/mixed/)从 56 组、992 种集合重新生成 62,986 条初始记录，字节相同。第 1 至 7 轮核对分组、输入输出、方向区间和摘要，未重跑这些细分。保向分支的 132,201 次和混合型前八轮的 7,431,551 次 `over` 为超预算暂缓，不能据此排除。
- 从[第 7 轮的输出](复核记录/十七边形/mixed/stage7.txt)接续到最后。3,272 条记录共 6,092 个方向区间。先由环、宽矩形、反射条件和直线检验处理 2,982 条，再以偏差比值处理 228 条。[余下 62 条](复核记录/十七边形/mixed/tail7.txt)中，同端投影处理 48 条，平移链处理 8 条，最后 6 条经细分排除。尾表及[完整末段日志](复核记录/十七边形/mixed/verified7.txt)与本次运行逐字节相同。

### 另写一套局部方程检验

[Z3 程序](audit/seventeen_smt.py)只从文稿的局部条件出发，不调用原几何程序，不读取搜索结果。令 $s=ia-kb$，在有限格点区域内对两行
```math
P_{s-a}+P_{s+b}+M_s=L_s=M_{s+a}+M_{s-b}+P_s
```
分别施加至多一项成立、两行的析取等价、原点被占用。选中的列还要求三个对应位置均可占用。外圈不强加全部方程，以放宽限制。先去掉几何禁区，以 $i-k\equiv0\pmod3$ 时 $P=M=1$、其余为零作正例。在二维格点和按 $i-7k$ 合并的格点上都可满足。

把实数变量与布尔变量一起交给线性实算术求解器。[本次输出](audit/seventeen-smt.txt)中，下列 27 组检验均为不可满足。

| 局部条件 | 组数 | 覆盖的方法 |
|---|---:|---|
| 宽矩形与 $b=7a$ | 3 | 直接保留 $a,b,t$，检验宽矩形、直线空隙和直线禁区，宽矩形还允许 $b=17/2$ |
| 偏差比值 | 7 | 让 $\alpha,\beta,\tau$ 直接取实数，保留严格不等式与零标号等式，无需按斜率分段 |
| 同端投影 | 2 | 每端各取 $m>0$ 使所有选中项满足 $m\le u<2m$。对有限非空集合可取最小值，等价于同端任意两项满足 $u'<2u$。在 $7a-b=17$ 上单独处理重合格点 |
| 平移链 | 15 | 分别检验禁止方向、向两边继续平移的必要性，以及删去相应列后的矛盾 |

另以[有理数程序](audit/seventeen_records.py)检查角域的相对内部和完整方向区间，逐条重分组，保留线段与边界。第 7 轮中 **974 条、2,788 个方向区间**落在这些检验的适用范围。[旧网格](复核记录/十七边形/grid/README.md)第 9 轮报错时留下的 **382 条、524 个方向区间**也都落在其中。两者来自同一批输入，不能相加。Z3 核查的对象是局部方程与列限制之间的矛盾。限制是否由几何推出、前面各轮是否覆盖全部情形以及程序是否始终向外舍入，仍是独立问题。

### 如何重复本次检查

从仓库根目录运行，保留 Python 断言。[对读输出](audit/five17-records.txt)对应首条命令。下面这组只需 Python 3.10 以上标准库与摘要工具。

~~~sh
python3 -B audit/records.py
python3 -B five/seventeen/audit.py --grid
shasum -a 256 -c SHA256SUMS
(
  cd heptagon5
  python3 -B checkpoint/verify_proof.py --sources-only
  python3 -B checkpoint/check_scope.py
  python3 -B checkpoint/replay/check_record.py
  python3 -B checkpoint/replay/test_evidence.py
)
~~~

下一组需要支持有符号 128 位整数的 C++17 编译器、[代数依赖](five/thirteen/requirements.txt)和 `z3-solver`（此次用 5.5.0.0）。[从头复算全部分支](复核记录/十七边形/README.md)另有命令。下列三个 `--part` 分开运行，避免输出目录冲突。

~~~sh
work=$(mktemp -d)
for part in python fixed direct
do
  python3 -B five/replay17.py --part "$part" --out "$work/$part" --jobs 5 || exit 1
done
python3 -B audit/seventeen_sample.py
python3 -B five/seventeen/check_reduction.py 复核记录/十七边形/mixed/stage7.txt \
  --jobs 3 --tail "$work/tail7.txt" > "$work/verified7.txt"
cmp "$work/tail7.txt" 复核记录/十七边形/mixed/tail7.txt
cmp "$work/verified7.txt" 复核记录/十七边形/mixed/verified7.txt
python3 -B audit/seventeen_smt.py
~~~

## 2026 年 12 月 29 日早版的核查范围

以下保留[早版报告](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/706a0e41fb699c7ae0c5bdb9d69d36f3089e98c6/VERIFICATION.md)的核查范围。该节的“本次”、9 个附加角带和未重跑求解器等说法只指早版。复现早版输出时请切换到该提交。

本次以[上版提交](https://github.com/yingqi-z20/congruent-polygon-dissections/tree/6268c958b1847d7534e9d963d622cc59166c8469)为比较起点。采用研究过程中保存的程序运行结果。本轮检查题意、关键推理、程序如何处理边界与预算、各份记录能否对应到同一输入，未重跑 Lean、几何枚举或求解器。下列命令只读取仓库内的文件。数值相符能发现抄录、漏传和对应错误，不能证明一条几何必要条件成立。

~~~sh
python3 -B audit/records.py
shasum -a 256 -c SHA256SUMS
~~~

[档案对读程序](audit/records.py)使用 Python 3.10 以上标准库并保留断言。[本次输出](audit/five-records.txt)与[各专题原有的复算记录](复核记录/README.md)分开保存。后者中的“本次”指各研究组定稿时所做的工作。所有研究稿均未经同行评审。

### 大文件与归档边界

[本次发布附件](https://github.com/yingqi-z20/congruent-polygon-dissections/releases/tag/five-2026-12-29)包括十一、十三边形各自的独立阅读与复算包、十一边形的 176 个分割树文件、十三边形的 1,249 个分割树文件和七边形的另一套压缩证书。`SUPPLEMENTS.sha256` 与所有附件放在同一目录即可用 `shasum -a 256 -c SUPPLEMENTS.sha256` 检查。主仓库的 `SHA256SUMS` 只覆盖仓库内除清单本身外的文件。核对 ZIP 中的分割树时，假定附件下载在与仓库并列的 `supplement` 目录，从仓库根目录运行以下命令。

~~~sh
python3 -I -S -B five/review/trees.py --verify ../supplement/undecagon-trees.zip
python3 -I -S -B five/thirteen/review/tree_archive.py --verify --archive ../supplement/tridecagon-trees.zip
~~~

本版逐文件比对了十一边形的 176 个原始流与 Mac 清单、十三边形的 1,249 个原始流与三组清单。上述命令只核对记录、字节与摘要。几何重算请看两篇的[十一边形说明](复核记录/十一边形/README.md)和[十三边形说明](复核记录/十三边形/README.md)。分卷包按本版的导航和公式格式重新打包。原日志中个别临时编译目录已缩写，保留诊断与数值。七边形的 `heptagon-lean-tight.zip` 是可选的压缩方案，另有自身的文件清单。请在独立副本中使用。核验本仓库的总定理无需该附件。

### 七边形的命题和证明依赖

1. **对象。** [Basic.lean](heptagon5/formal/Hepta/Basic.lean) 以单位圆七点的实凸包为母图，用至少一个非退化有限凸包的并表示原型。每个有限凸包都是闭凸多边形，反过来一般的多边形并可用共同细分或三角剖分写成这种形式。`Fin 5` 索引五个平面等距同构，每个都作用于整个原型。覆盖要求集合相等，互斥只对内部作要求。[展开式](heptagon5/formal/GoalCheck.lean)逐项写出了这些条件。[独立陈述比较](heptagon5/checkpoint/replay/first-stage/goal/clean-statement.log)给出定义相等，改成八边形或四份后均不相等。另见[相似变换](heptagon5/checkpoint/Similar.lean)和[不编号的五区域表述](heptagon5/checkpoint/replay/Regions.lean)。
2. **收尾。** [DualAll](heptagon5/formal/Hepta/DualAll.lean) 对下标 0 至 21 分情况，用每个角带的 `done` 证明 `Offset.Dual.all_closed`，将它代入 [`not_five_of_dual`](heptagon5/formal/Hepta/OffGoal.lean) 得到总定理。这里需要的是整个初始区间和空的符号假设。[证明体计数](heptagon5/checkpoint/replay/leaf-apple.log)与[生成清单](heptagon5/checkpoint/dual/counts.csv)逐带逐列相符，共 1,639,534 个末端情形。[依赖追踪](heptagon5/checkpoint/final-verify.log)列出 22 个根，未用旧的 `Offset.Verified` 或 C++ 的 298,344,016 盒扫描。
3. **版本。** [清单](heptagon5/checkpoint/sources.sha256)所列 4,511 项已逐文件核对。其中文件夹 `formal/Hepta/` 有 4,502 个子模块，另有库入口、目标、审计、旧验证器与五个构建或许可文件。[首次输出](heptagon5/checkpoint/replay/primary/top-goal.log)、[本机输出](heptagon5/checkpoint/final-goal.log)和[分阶段重建输出](heptagon5/checkpoint/replay/first-stage/goal/clean-goal.log)一致。665 条[声明查询](heptagon5/logs/lean-audit.log)中，总定理只列 `propext`、`Classical.choice`、`Quot.sound`。[两次 Linux 构建的 22,515 项产物摘要](heptagon5/checkpoint/replay/first-stage/goal/full-compare.log)相同。本机曾复用 Linux 的角带产物。

**普通构建和附加重放要分开读。** 总定理已经有完整 Lean 证明。归档中附加的空环境重放记录覆盖 [6 号](heptagon5/checkpoint/replay/first-stage/fresh6.log)及 [0、1、5、7、8、13、14、20 号](heptagon5/checkpoint/replay/first-stage/replay/)共 9 个角带。`DualAll` 的[普通重放](heptagon5/checkpoint/replay/first-stage/replay/Hepta.DualAll.log)在导入环境执行。[抽象拼接检查](heptagon5/checkpoint/replay/first-stage/goal/clean-join.log)临时把 23 个实参替换成有类型的参数。上述附加记录未覆盖所有分支的空环境重放。完整构建、辅助审计及运行成本见[工程说明](heptagon5/README.md)。

### 十一边形怎样关闭上版的两个分组

- **先核对归约的前提。** 对 $p=11,13$ 都有 $\gcd(p,210)=1$，且 $2\varphi(p)-p$ 分别为 9 和 11。先用[旋转伙伴排除](five/旋转伙伴.md)再作[反射分类](oddsmall/prime.zh.md)。三阶分组那一项有四份保向、一份反向的前提。六阶分支只取实位移表示，代入 $v=-u,\ b=a/v$ 得 $a+uB=v(b-B)$，不依赖附带的大群阶下界。共同中心一项的商阶 $q>2p$ 排除 $u^{2ph}=1$，只排除了相应的共振，不能据此忽略其他等号。
- **修正的顶点条件。** $p_5,p_6$ 相邻，不能用直径障碍排除两者同时属于 $X$。修订稿先要求至少含一个。[原有集合记录](复核记录/十一边形/顶点子集.txt)的 47 个候选中有 13 个同时包含二者。最后两组才用 $5-m\le |I|\le d+1$ 和 $d=4-m$ 得到每对恰取一个，且整段连续。投影估计已同时计入源和目标位移系数，[校订说明](five/review/严谨复核.md)给出余量。集合同取的情形和误差估计是阅读旧稿时最需要订正之处。
- **从输入到排除。** 逐条将[五顶点输入](five/mixed/logs/04.txt)的 588 行和[四顶点输入](five/mixed/logs/13.txt)的 960 行按原换行符做 SHA-256，与[逐行表](five/positive/logs/trace.tsv)的分组、行号、摘要、未决数对读。方向区间分别为 1,097 和 1,733 个。旧文件名[未决区域.csv](five/mixed/未决区域.csv)描述中间态，含单点和开线段。超预算分别发生 9,209 和 7,714 次，属于暂缓判断。四顶点组另有 12 条续算记录。两组最终都为零。[末段推导](five/positive/证明.md)还依赖 11 个整数角邻域的证书。
- **信任范围。** [Orbit.lean](five/positive/formal/README.md)从二值序列、周期和禁区等假设证明递推。把几何输入送入这些假设、角域穷尽性和区间误差仍需结合[定理 40](five/十一边形.md)、[代数复核](five/review/代数复核.md)、[计算复核](five/review/计算复核.md)及[两平台记录](复核记录/十一边形/README.md)审阅。

### 十三边形怎样处理连续参数

- **顶点趋近。** [等差角](five/thirteen/等差角.md)在顶点沿开内角内的点列取极限。被选中的列给出闭包含，未被选中不能推出极限点在闭集外。两支撑弧的中心差严格介于零和一步时，公共部分含两个不平行法向，故支撑点相同。再交两个等宽内角才得到方向限制。中心差为零或一步的处理另用不共振或保留端点。这里不能把一次趋近当作占满整个内角。
- **覆盖计数。** $h=9,12,\ldots,36$，每阶取 $\varphi(h)/2$ 个本原步长，$6\mid h$ 时有两种定向。合计 70 组，每组 16 带。对照[原日志](five/thirteen/logs/ap.txt)和[分割树逐带表](复核记录/十三边形/trees/ap/bands.tsv)，1,120 个键无缺项、无重复，末端数逐带相等，共 259,760,564。两带额外使用方向判据，共排除 49,781 个末端盒。加上三阶 2,252,087 和六阶 149,531,449，合计 411,544,100。旋转伙伴的 1,458 个区间、混合型的多面体均另计。
- **整数步。** [有向环引理](five/thirteen/整数步.md)中每个占用点有出边，有限图内有简单环。步数 $m,n$ 满足 $m-n\equiv0\pmod6$。在 $2\rho+\max(|\alpha|,|\beta|)\le1$ 与严格的余数界下，每一步的余数差不能额外跳一个整数，沿环相加即 $m\alpha=n\beta$。当最近整数 $A=0$，由 $a\le1/4,\ a+b\ge2/3$ 及距整数至多 $1/4$ 推出 $B\ge1$。$B\le12$ 还用到[混合型第 2 节](five/thirteen/混合型.md)的 $b<12$ 或 $b<11$。本版在正文补明这项前提。
- **八轮衔接。** 对[188 个顶点集合](复核记录/十三边形/mixed/forms.txt)按分组核对每轮输入、输出和文件摘要。第 1 轮结束的 2,788 条记录按对应集合展开成第 2 轮的 7,070 条输入，轮号从零开始。其余各轮逐组接续，最后为空。624,854 次位移测试超预算时保留可能性，未把它们作为矛盾。[macOS 汇总](复核记录/十三边形/darwin.txt)与 [Linux 八轮汇总](复核记录/十三边形/mixed/summary.txt)逐字节相同，[读回分割树的核验记录](复核记录/十三边形/trees/darwin.log)也报告通过。两边共用部分实现。这些结果不能单独证明一条几何剪枝有效。仍须审阅[定理 41](five/十三边形.md)、[连续参数的计算说明](five/thirteen/计算说明.md)、[交叉核验说明](five/thirteen/复核说明.md)和[原始记录](复核记录/十三边形/README.md)。

### 扇区实例

[12 例](concrete/sector_examples/README.md)均来自已发表在本仓库的通用公式。页面内嵌的数据按每题核对了 $n,k$、原型块数和整体放置数。源码先将平移、共轭和转动作用于整份，再检查每个扇区内的包含和有向边界抵消。沿每条支撑直线比较起止事件可兼容长短边拼接。覆盖重数之差跨过一般边段时不跳变，远处为零，再用闭包覆盖边界。完整整数几何检验见[原核验器](concrete/sector_examples/build.py)。

## 2026 年 12 月 27 日的历史复核

以下正例、三角形和判定专题的运行记录沿用[上版](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/6268c958b1847d7534e9d963d622cc59166c8469/VERIFICATION.md)。其中的“本次”“本版”指当次复核。旧七边形工程只查询了 62 条声明，[当时记录](audit/lean-check.txt)和[早期 118 页合订稿](output/pdf/正七边形的全等五分.pdf)留作对照。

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
