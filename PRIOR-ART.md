# 在先工作与原创性核查

[首页](README.md) · [结果导读](RESULTS.md) · [题表比对](baseline/README.md) · [复核说明](VERIFICATION.md)

## 2026 年 12 月 31 日核查

**本次公开的增量包括已有论证的 Lean 实现、进一步的条件性结论和两篇反证初稿。** 检索到的来源没有给出与本稿同模型的正二十三、二十九边形五分的独立在先解答。两稿本身尚待复核。本文不主张数学优先权，也不按代码命中率判断数学原创性。

### 题目、结论和依赖

| 主题 | 来源和本次增量 |
|---|---|
| 正二十三、二十九边形五分 | [上游公开题表](https://github.com/dtq1997/polygon-dissection/blob/7d051b8f42f3624cbc310ce7bf584a1732cc9031/table/table.zh-CN.svg)两格均为未定。本项目[上版](https://github.com/yingqi-z20/congruent-polygon-dissections/tree/ac8c6c5121e1be2c278d9aa60949a3a6766f2dcf)已有分类和部分分支。[二十三](five/twentythree/derive.py)、[二十九](five/twentynine/derive.py)边形均由十九边形程序派生，新增角域处理、位移估计、局部检验及各支汇合。共同程序会传递共同错误 |
| 正三角形七分 | [论坛问题](https://chaoli.club/index.php/12478)和本项目先前的[有限朝向研究](triangle7/README.md)在前。[一般朝向](triangle7/general/README.md)进一步限制不含半转的无限群并作有限普查。仅允许三角形、凸原型、连通性或定向受限的分割与本模型须分开核对 |
| 正面构造和一般几何 | [坐标证明](formal/构造与坐标.md)、[反射必要性](formal/反射必要性.md)、[平移类下界](formal/平移类下界.md)和[片数](formal/TrianglePieces/README.md)均链接到已有研究稿。本次加入形式化与部分新的证明步骤。两组十四份坐标早已公开。三角形、六边形构造与外部已有定理有交集，见[逐条对照](formal/外部结论.md)，不把所有可行题号列为新发现 |
| 九边形 24 等分 | [首版手稿和权表](https://github.com/yingqi-z20/congruent-polygon-dissections/tree/3aafb5bdf28d62e597892eff96509c83c35f427c/odd8/nine24)已经公开，[论坛](https://chaoli.club/index.php/12478)也提到此例。[本次 Lean 定理](existence/Existence/Nine.lean)完成从这些数据到闭多边形分割的证明。生成器重用[原稿的精确算术](odd8/nine24/verify.py)。不作为新解题号 |
| 保向整除族 | [上游综述](https://github.com/dtq1997/polygon-dissection/blob/7d051b8f42f3624cbc310ce7bf584a1732cc9031/README.zh-CN.md#L17)已列正 $2m$ 边形的 $km$ 等分及中心扇区合并。这里的[保向证明](existence/Existence/Direct.lean)使用折带配对，逐一证明放置的线性部分是单位复数乘法。[保向整数化接口](existence/Existence/DirectParent.lean)由[同项目草稿](families/形式化评估/草稿/Direct.lean)发展而来。无意主张一般存在性或保向构造的首创 |
| 整数化和配平 | [本项目早先的引理 E](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/6268c958b1847d7534e9d963d622cc59166c8469/families/整数化.md)已有手稿。[dtq1997 的证明说明](https://github.com/dtq1997/polygon-dissection/blob/7d051b8f42f3624cbc310ce7bf584a1732cc9031/proofs/scale.md#L59-L61)区分正实权、有号整数权与零一匹配，明确回引该稿。此次加入的是[局部零一流定理](integerization/Rounding/Observation.lean)、[通用几何接口](integerization/Rounding/Parent.lean)等 Lean 实现。上游引用不构成独立认证 |
| 无穷族勘误 | [修订](families/勘误.md)纠正本项目计数错误并给出等阶特例。高段和大边数下端仍使用 [dtq1997 的定理 1、3](https://github.com/dtq1997/polygon-dissection/blob/7d051b8f42f3624cbc310ce7bf584a1732cc9031/proofs/explicit.md)。[本次 Lean 核对](audit/Intervals.lean)只证参数衔接，各项几何构造是显式假设。修订的是本项目短区间中较小旋转阶的门槛，不涉及上游定理 1 的公因数门槛 |

[题表差异](baseline/README.md)可用 [table31.py](audit/table31.py)复核。505 个项目待解格中，97 项有上游待核可分标记。其中三项此前已有相应标记。涉及公因数条件的记录另有项目内审读，本次重查的两个辅助 Lean 引理各自带有数值假设，尚未验证该条件的全部几何构造。正十九边形五分的上游待核反证及五个正例、十七边形五分的相关条目均回引本项目。只引用公开表格，未收录其他作者待核的底稿，也不把题表标记当作数学复核。

截至发布前复查，[上游随后一次更新](https://github.com/dtq1997/polygon-dissection/commit/8851d8a9a2c11e8a9de63c62baaac30c62582506)改动了网站的来源和结果说明，没有改变本次比对的 SVG。由其引用进一步核对了两项原文。

* [Nazarov 问题集 N230](https://github.com/paatai/nazarov-problems/blob/17c220ff840850c7949b5fc9bca8d2bfe952c42d/problems/N230-dividing-an-equilateral-triangle-into-n-congruen/problem.tex#L90-L95)将正三角形 $3m$ 份的两篇手稿归于本项目，并报告曾独立编程核验偶数倍构造的有限证书。它还列出 dtq1997 基于另一组排列的 Lean 证明。这是对旧文的外部复核记录，不能当作本批 Lean 代码的认证。[该条目摘要](https://github.com/paatai/nazarov-problems/blob/17c220ff840850c7949b5fc9bca8d2bfe952c42d/problems/N230-dividing-an-equilateral-triangle-into-n-congruen/problem.tex#L42-L49)仍将一般七分列为未解。
* [nwsteg 的定向计数同余](https://github.com/nwsteg/ngon-dissections/blob/9f1e3ed59f633875d8aa29024f94ac1dac70bae0/six/balance.md#L13-L51)在 $n\ge5,k\ge3$、同向相对转角落在素数幂 $p^e$ 的共同网格且 $p\nmid k$ 时，限制两种定向的份数模 $p$ 相等。[本项目六分定理](formal/反射必要性.md)要求边数为奇数且非三的倍数，不预设这样的共同角网格。在交集内应同时注明已有同余限制。

### 文献检索范围

检索中文及英文题名、题号和近义表述，包括“正二十三边形、正二十九边形、全等五分、不连通”、`regular 23-gon`、`regular 29-gon`、`regular nonagon 24 congruent parts`、正九边形 24 等分、`five congruent parts`、`monohedral tiling`、`equilateral triangle seven congruent pieces`、`translates` 和 `rounding Borel flows`。重点对读公开题表、可定位的原文、MathOverflow、Math Stack Exchange 和 arXiv 记录。需要区分以下几种模型。

* Basit 与 Lángi 的[正多边形单形铺砌分类](https://arxiv.org/abs/2109.14264)处理 $n\ge5$ 且至多三块拓扑圆盘。这里的五分允许每份不连通、有孔。
* Marks 与 Unger 的 [Borel 化圆为方](https://annals.math.princeton.edu/2017/186-2/p04)和 Bowen、Kun、Sabok 的 [Borel 流取整](https://arxiv.org/abs/2212.03785)是相关工作。取整、轨道和匹配方法已有先例。这里需要在指定图上保散度、选零一值，并在几何应用中用有限仿射测试读回多边形。仅有 Borel 正则性不蕴含最后一步。

检索不能覆盖未公开结果、未被索引的网页、全部语种及各篇附录中的同义命题。形式化确认的是具体命题的推导。它本身不能确定思想来源或证明首创。

### 源码、署名与回引

[清单](audit/review31-inputs.txt)选取本次在 `formal`、`integerization`、`existence`、`families`、`five`、`triangle7` 和 `audit` 下新增的 1,450 份非空文稿及程序，含自动生成的 Lean 证书，不包括日志和只改动旧稿的文件。[脚本](audit/review31_overlap.py)对照文件 SHA-256，并按[旧规则](audit/compare.py)去空白、取连续六个非空行且至少 150 字节的窗口。本批有 90,670 种不同窗口。[逐对输出](audit/review31-overlap.txt)中，四份外部归档共 2,736 个非空普通文件，无完整文件相同。dtq1997 对应 13 对文件、610 对窗口。其余三库在两项检查中均未命中。

1. [CommonPartner](formal/Poly/CommonPartner.lean)、[CommonPartnerMarks](formal/Poly/CommonPartnerMarks.lean)、[CommonPartnerOwners](formal/Poly/CommonPartnerOwners.lean)和[DirectSixKernelStep](formal/Poly/DirectSixKernelStep.lean)经 Hepta 或直接改编自 [RegThree](https://github.com/dtq1997/polygon-dissection/tree/cca097a75c1275f8a2d561c9a6cfe4070d8b05ca/RegThree)。上游 EvenAngles 也有同源片段。保留文件头、[本批改编说明](formal/NOTICE)、[Hepta 署名](heptagon5/formal/NOTICE)和[许可证](heptagon5/formal/LICENSE)。
2. [LineBalance](formal/Poly/LineBalance.lean)扩展本项目旧版 [Hepta/Balance](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/706a0e41fb699c7ae0c5bdb9d69d36f3089e98c6/heptagon5/formal/Hepta/Balance.lean)。与之重合的 [Parallel29](https://github.com/dtq1997/polygon-dissection/blob/7d051b8f42f3624cbc310ce7bf584a1732cc9031/EvenAngles/Parallel29.lean#L1-L4) 和 [TipTotal29](https://github.com/dtq1997/polygon-dissection/blob/7d051b8f42f3624cbc310ce7bf584a1732cc9031/EvenAngles/TipTotal29.lean#L1-L4) 文件头均注明由同一旧稿改编。沿平行线取常值权重的想法已见于上游，这里推广到加法交换群取值。
3. 对照本项目上一版选取的 5,924 份材料，另有 23 对文件、503 对窗口相合，主要为 Hepta 及历次五等分的程序。不同窗口会共享代码行。生成程序运行后才复制的旧代码、短段、翻译和改写都可能漏检。

在有上版提交的 Git 工作区运行 `python3 -B audit/review31_overlap.py ./archives`。把以下各提交的源码归档放在 `archives` 中，使用第二列的文件名。脚本核对提交号，直接读取压缩包。

| 公开版本 | 归档名 |
|---|---|
| [dtq1997/polygon-dissection](https://github.com/dtq1997/polygon-dissection/tree/7d051b8f42f3624cbc310ce7bf584a1732cc9031) | [dtq.tar.gz](https://codeload.github.com/dtq1997/polygon-dissection/tar.gz/7d051b8f42f3624cbc310ce7bf584a1732cc9031) |
| [4454aa/even-sided-regular-polygons-in-eight](https://github.com/4454aa/even-sided-regular-polygons-in-eight/tree/58164fb0e1e9445e7ec496ec8349800b1ea84c4a) | [4454.tar.gz](https://codeload.github.com/4454aa/even-sided-regular-polygons-in-eight/tar.gz/58164fb0e1e9445e7ec496ec8349800b1ea84c4a) |
| [kermanx/regular-polygon-dissections](https://github.com/kermanx/regular-polygon-dissections/tree/b5f1b1c66081ce1ae2e5576de67c051e032a8951) | [kermanx.tar.gz](https://codeload.github.com/kermanx/regular-polygon-dissections/tar.gz/b5f1b1c66081ce1ae2e5576de67c051e032a8951) |
| [kuyanov/mathpuz-solver](https://github.com/kuyanov/mathpuz-solver/tree/af5fbe3f1d1d77409af27975aac7d7d352e063c1) | [kuyanov.tar.gz](https://codeload.github.com/kuyanov/mathpuz-solver/tar.gz/af5fbe3f1d1d77409af27975aac7d7d352e063c1) |

下文保留各次发布时的记录，时态和上游标记均以当次快照为准。12 月 30 日连续区间原下端已撤回，以[修订表](families/扩展/README.md)为准。

## 2026 年 12 月 30 日核查（旧快照）

**在查到的材料中，未找到五个新增正例或正十九边形五分反证在相同模型下的独立在先解答。** 这里只报告检索结果，不主张优先权。五个正例有可复算的存在性证明稿，十九边形仍是待核初稿。问题来源、论证来源、计算复现和文本重合分别核对。

### 逐题核对

* [超理论坛原题与讨论](https://chaoli.club/index.php/12478/0)和 [dtq1997 的分类问题](https://github.com/dtq1997/polygon-dissection/blob/8e810ecad860ca72449ed6d233bb2cb40adda761/site/data/open_problems.json#L128-L135)早已覆盖这类问题。以母图、份数、全等、分割、非连通、monohedral tiling、congruent parts 等词组合检索，并核对题表和稿件本身。只选相同模型作直接对照，即每份为有限个非退化闭多边形的并，可反射、可带孔、可不连通，同一份共用一个刚体运动或反射等距变换。
* [上游题表的十边形三格](https://github.com/dtq1997/polygon-dissection/blob/8e810ecad860ca72449ed6d233bb2cb40adda761/table/table.zh-CN.svg#L856-L868)、[十五边形 16 份](https://github.com/dtq1997/polygon-dissection/blob/8e810ecad860ca72449ed6d233bb2cb40adda761/table/table.zh-CN.svg#L1006)、[三十边形 26 份](https://github.com/dtq1997/polygon-dissection/blob/8e810ecad860ca72449ed6d233bb2cb40adda761/table/table.zh-CN.svg#L1466)均为原问题未定。项目[早期两组候选](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/20c253e6f6d43e15033f322436378116d00da147/hexagon/待解候选.md)已有部分路径和近似权重。本版补入可逐项抵消的精确数值、[闭走调权](hexagon/闭走调权.md)、严格扣权余量及[第二套核验](hexagon/crosscheck/README.md)。沿用[配平与整数化](families/README.md)等一般方法。
* [九边形](https://github.com/dtq1997/polygon-dissection/blob/8e810ecad860ca72449ed6d233bb2cb40adda761/table/table.zh-CN.svg#L815)和[十九边形](https://github.com/dtq1997/polygon-dissection/blob/8e810ecad860ca72449ed6d233bb2cb40adda761/table/table.zh-CN.svg#L1115)五分仍未定。九边形的密度逼近不能作可分记录。上游[十七边形的条目](https://github.com/dtq1997/polygon-dissection/blob/8e810ecad860ca72449ed6d233bb2cb40adda761/site/data/impossibility.json#L185-L229)引用[本项目上版](https://github.com/yingqi-z20/congruent-polygon-dissections/tree/20c253e6f6d43e15033f322436378116d00da147)，故不作独立验证或独立在先解。十七边形本次变化在于项目内复核。
* [Basit 与 Lángi](https://arxiv.org/abs/2109.14264)处理两块或三块全等拓扑圆盘。[MathOverflow 的问题](https://mathoverflow.net/questions/397414/cutting-of-a-regular-polygon-into-congruent-pieces)另有中心位置条件，[Math.SE 的讨论](https://math.stackexchange.com/questions/3629005/congruent-partitions-of-regular-polygons)涉及连通性。这些条件均影响结论能够转用的方向。
* [素数边猜想](CONJECTURE.md)是本项目较早公开的问题。新稿的旋转伙伴排除、保向非等差角排除和混合型间距界仅处理各自的分支。[七边形六分](heptagon6/README.md)也已有[外部题目](https://github.com/dtq1997/polygon-dissection/blob/8e810ecad860ca72449ed6d233bb2cb40adda761/site/data/open_problems.json#L344-L354)。对这些中间引理及其他未解题的局部进展，未逐条判定首出处。

### 统一门槛和连续区间的来源

| 项目 | 已有结果与本版的关系 |
|---|---|
| $A(3),A(6)$ | [dtq1997 定理 2](https://github.com/dtq1997/polygon-dissection/blob/8e810ecad860ca72449ed6d233bb2cb40adda761/proofs/explicit.md#L121-L129)给出两个上界 11,000。[本版](families/扩展/三倍与六倍/README.md)给出 3,800 的充分界，沿用分层、初权、斜格平移与高位逼近，改动角向求积、归一化权重的合并顺序和边上费用估计。没有证明 3,800 最优。 |
| 连续区间（旧下端已撤回） | [本项目低段稿](families/扩展/任意两阶/README.md)覆盖从 $n+\max(32768,\lceil\sqrt n\rceil)$ 到 $n+\lfloor n^2/700\rfloor$ 的区间。$n\ge98304$ 时接上[外部定理 1](https://github.com/dtq1997/polygon-dissection/blob/8e810ecad860ca72449ed6d233bb2cb40adda761/proofs/explicit.md#L21-L23)的高段，$n\ge2^{30}$ 时已有[外部定理 3](https://github.com/dtq1997/polygon-dissection/blob/8e810ecad860ca72449ed6d233bb2cb40adda761/proofs/explicit.md#L157)。不把整段或既有上端归作本版新结果。 |
| 渐近结果 | [两轨道模型](families/扩展/README.md)的高阶项有额外放置限制。一般分割中的可行构造仍然可用，但上界不能直接外推。 |

[研究时引用的外部版本](https://github.com/dtq1997/polygon-dissection/blob/5580f2385526b3a9e7533049b0f52cfb69ac5e63/proofs/explicit.md)和本轮检查的版本都保留。双方稿件有共同依赖和交叉引用。这里核对了陈述、参数及区间接合，没有独立重证所引全部附录。

### 可复查的源码及文本对照

[输入清单](audit/progress-inputs.txt)含 542 份新增非空文稿和程序，包含本版核验代码。对照原始字节摘要，以及去空白后连续六个非空行、合计至少 150 字节的窗口。共 32,833 种本地窗口。外部四个版本均无整份相同文件或窗口匹配。项目上版所选 751 份材料有 45 对文件、1,320 对窗口重合。十九边形的 `poly.hpp` 和 `project.hpp` 与十三、十七边形的同名文件分别完全相同。十七边形的复核程序复用旧题代码，另有[二十三边形从十九边形程序生成的部分](five/twentythree/derive.py)。[结果清单](audit/progress-overlap.txt)给出逐对计数。

在含[上一提交](https://github.com/yingqi-z20/congruent-polygon-dissections/tree/20c253e6f6d43e15033f322436378116d00da147)的 Git 检出中，下载以下固定归档并按链接文字命名。复查时无需解压。原始题表另存为 `upstream.svg`。本次没有改变[起始表](baseline/README.md)。

| 对照项目 | 归档文件 |
|---|---|
| [dtq1997/polygon-dissection](https://github.com/dtq1997/polygon-dissection/tree/8e810ecad860ca72449ed6d233bb2cb40adda761) | [dtq.tar.gz](https://codeload.github.com/dtq1997/polygon-dissection/tar.gz/8e810ecad860ca72449ed6d233bb2cb40adda761) |
| [4454aa/even-sided-regular-polygons-in-eight](https://github.com/4454aa/even-sided-regular-polygons-in-eight/tree/58164fb0e1e9445e7ec496ec8349800b1ea84c4a) | [4454.tar.gz](https://codeload.github.com/4454aa/even-sided-regular-polygons-in-eight/tar.gz/58164fb0e1e9445e7ec496ec8349800b1ea84c4a) |
| [kermanx/regular-polygon-dissections](https://github.com/kermanx/regular-polygon-dissections/tree/b5f1b1c66081ce1ae2e5576de67c051e032a8951) | [kermanx.tar.gz](https://codeload.github.com/kermanx/regular-polygon-dissections/tar.gz/b5f1b1c66081ce1ae2e5576de67c051e032a8951) |
| [kuyanov/mathpuz-solver](https://github.com/kuyanov/mathpuz-solver/tree/af5fbe3f1d1d77409af27975aac7d7d352e063c1) | [kuyanov.tar.gz](https://codeload.github.com/kuyanov/mathpuz-solver/tar.gz/af5fbe3f1d1d77409af27975aac7d7d352e063c1) |

[本次上游题表的原文件](https://raw.githubusercontent.com/dtq1997/polygon-dissection/8e810ecad860ca72449ed6d233bb2cb40adda761/table/table.zh-CN.svg)的 Git blob 为 `73016568dca0075764be05296611c002c91f7551`。

~~~sh
python3 -B audit/progress_overlap.py ./archives
python3 -B audit/progress.py --svg upstream.svg
~~~

比对不涵盖全部旧稿的改写部分、网格、日志或未公开工作，不能发现所有短段、重排、翻译、数学同构或共同思路。题表未定、未检到文献以及没有文本命中，均不足以证明首创。

---

以下保留[12 月 29 日及此前的核查原文](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/20c253e6f6d43e15033f322436378116d00da147/PRIOR-ART.md)。历史状态和旧版脚本对应当时的提交。

## 2026 年 12 月 29 日续版

**本轮查阅的公开材料中，未找到独立在先的正十七边形同模型全等五分完整反证或可行构造。** 这里的模型允许反射、孔洞和不连通，要求每份是同一有限闭多边形并的整体等距像。[初稿](five/十七边形.md)尚待独立复核。检索结果不能证明优先权，也不能认证论证正确。

### 问题来源和已有结果

- [超理论坛原帖](https://chaoli.club/index.php/12478/0)讨论这种全等分割。[dtq1997 的问题清单](https://github.com/dtq1997/polygon-dissection/blob/b4cf42126b68741fbbc8308f40350aefddc858c6/site/data/open_problems.json#L128-L134)已问到除三角形外、边数为奇数且不被 5 整除的正多边形有无五等分实例。十七边形是其中一例。[同一快照中的题表](https://github.com/dtq1997/polygon-dissection/blob/b4cf42126b68741fbbc8308f40350aefddc858c6/table/table.zh-CN.svg#L1055)将 $(17,5)$ 标为未定。题表有助于定位问题，未定标记本身并不能排除其他出处。
- 该项目的[七、十一、十三边形记录](https://github.com/dtq1997/polygon-dissection/blob/b4cf42126b68741fbbc8308f40350aefddc858c6/site/data/impossibility.json#L41-L177)明确链接到[本项目早版](https://github.com/yingqi-z20/congruent-polygon-dissections/tree/fd1469c2ff08a2f87818a9af66350a460bdbe92e)，[旋转伙伴限制](https://github.com/dtq1997/polygon-dissection/blob/b4cf42126b68741fbbc8308f40350aefddc858c6/site/data/impossibility.json#L482-L519)也引用本项目。这些是对已有工作的引用，计一次来源。七边形此次增补的是[全部角带的复核证据](heptagon5/checkpoint/replay/README.md)，原定理和 Lean 源码没有改变。[RegThree 的署名与许可](heptagon5/formal/NOTICE)继续保留。
- [Basit 与 Lángi](https://arxiv.org/abs/2109.14264)处理两块或三块拓扑圆盘形拼块。[MathOverflow 提问](https://mathoverflow.net/questions/397414/cutting-of-a-regular-polygon-into-congruent-pieces)增加中心严格位于某一块内部的条件。[Math.SE 讨论](https://math.stackexchange.com/questions/3629005/congruent-partitions-of-regular-polygons)关注连通分割。这些材料未给出本题所需的五个任意有限多边形并的判定。
- 检索覆盖上述项目、论坛、arXiv 及中英俄文网页。按“正十七边形、全等、五等分”、`regular heptadecagon`、`regular 17-gon` 配合 `five congruent parts`、`dissection`、`disconnected`，以及俄文十七边形和五份等词检索。未穷尽未索引附件、付费数据库、其他语言及私人通信，也未对每一条辅助引理给出最早出处。

### 哪些工作是本次新增的

[旋转伙伴](five/旋转伙伴.md)、[素数情形的分类](oddsmall/prime.zh.md)、[三阶分组](five/h3/证明.md)、[六阶实位移](five/offset/证明.md)以及[十三边形的轨道方法](five/thirteen/混合型.md)在本项目前版已有。用零一占用方程、有限格点和区间细分的思路也已使用过。

本次新增的是将各支落实到十七边形的[顶点集合、角域和计算记录](复核记录/十七边形/README.md)，以及针对剩余情形的[末段论证](five/seventeen/缩减.md)。值得逐条比较的步骤包括用两个端点的不同投影下界排除整个矩形、偏差比值的等号情形、同端两条投影的约束和非零微小平移链。[局部方程的 Z3 编码](audit/seventeen_smt.py)是本次复核工具，与原程序共享数学假设。其结论范围见[发布复核](VERIFICATION.md)。

### 源码和文稿比对

[比对程序](audit/seventeen_overlap.py)对本轮十七边形的 34 份文稿、程序和复核脚本做 SHA-256 全文件比对。另沿用[原方法](audit/compare.py)，去除空白，取连续 6 个非空行且合并后至少 150 字节的片段。输入有 2,092 种片段。以下四个固定快照共含 2,523 个非空普通文件，片段检查仅取脚本列出的文本后缀。[结果](audit/seventeen-overlap.txt)没有整文件相同或命中片段的外部配对。短片段、改写、翻译和思路复用均可能绕过这项筛查。

| 固定提交 | 复算所用文件名及下载 | 非空文件 |
|---|---|---:|
| [dtq1997/polygon-dissection](https://github.com/dtq1997/polygon-dissection/tree/b4cf42126b68741fbbc8308f40350aefddc858c6) | [dtq17.tar.gz](https://codeload.github.com/dtq1997/polygon-dissection/tar.gz/b4cf42126b68741fbbc8308f40350aefddc858c6) | 1394 |
| [4454aa/even-sided-regular-polygons-in-eight](https://github.com/4454aa/even-sided-regular-polygons-in-eight/tree/58164fb0e1e9445e7ec496ec8349800b1ea84c4a) | [4454.tar.gz](https://codeload.github.com/4454aa/even-sided-regular-polygons-in-eight/tar.gz/58164fb0e1e9445e7ec496ec8349800b1ea84c4a) | 24 |
| [kermanx/regular-polygon-dissections](https://github.com/kermanx/regular-polygon-dissections/tree/b5f1b1c66081ce1ae2e5576de67c051e032a8951) | [kermanx.tar.gz](https://codeload.github.com/kermanx/regular-polygon-dissections/tar.gz/b5f1b1c66081ce1ae2e5576de67c051e032a8951) | 172 |
| [kuyanov/mathpuz-solver](https://github.com/kuyanov/mathpuz-solver/tree/af5fbe3f1d1d77409af27975aac7d7d352e063c1) | [kuyanov.tar.gz](https://codeload.github.com/kuyanov/mathpuz-solver/tar.gz/af5fbe3f1d1d77409af27975aac7d7d352e063c1) | 933 |

将四个归档按上表文件名保存在同一目录，运行 `python3 -B audit/seventeen_overlap.py 归档目录`。程序核对归档中的提交标识，只读取文件内容。

另对照本项目 145 份旧文件，共有 **436 对相同片段**。其中 [logic.hpp](five/seventeen/logic.hpp) 与[旧版逻辑程序](five/mixed/logic.hpp)相同，[poly.hpp](five/seventeen/poly.hpp) 与 [project.hpp](five/seventeen/project.hpp) 分别沿用十三边形的[多边形运算](five/thirteen/poly.hpp)和[投影程序](five/thirteen/project.hpp)。[等差角程序](five/seventeen/ap17.cpp)改自[十三边形版](five/thirteen/ap13.cpp)，[复算入口](five/replay17.py)直接导入[已有函数](five/replay13.py)。上述复用未列为原创贡献。

## 2026 年 12 月 29 日早版

以下保留[早版的检索记录](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/706a0e41fb699c7ae0c5bdb9d69d36f3089e98c6/PRIOR-ART.md)。其中的“本次”和对外部题表的描述均指当时列出的具体快照。

检索的命题要求把**同一个有限闭多边形并作为整体**作五个等距像，允许孔洞、不连通与反射，覆盖母图且各像内部两两不交。检索同时区分同题结论、适用范围、方法、程序与首次公开时间。**在本次检索范围内，未找到正十一、十三边形同模型五等分的独立在先完整反证，也未找到先于本次发布的独立同题七边形 Lean 总证明。** 这项判断有检索边界，不能确定全球优先权。十一、十三边形两稿的数学有效性也仍需独立审阅。

### 公开记录与证据类型

| 对象 | 可查的先行工作 | 这次公开的增量 |
|---|---|---|
| 正七边形五等分 | [本项目上版](https://github.com/yingqi-z20/congruent-polygon-dissections/tree/6268c958b1847d7534e9d963d622cc59166c8469)已给出不可能性稿和部分形式化。[超理论坛第 16 楼](https://chaoli.club/index.php/12478/0)引用本项目。[dtq1997 的分项记录](https://github.com/dtq1997/polygon-dissection/blob/90d3b09226c2cd14642e6bd63b04531fb8e2acf4/site/data/impossibility.json)将原稿归于本项目，报告曾分段复核并复跑有限排除，当时只见部分 Lean 证明 | 本次提供[无条件的总定理](heptagon5/formal/Hepta/DualAll.lean)、[展开题意](heptagon5/formal/GoalCheck.lean)及构建记录。上版的结论、他人对旧稿的核查和这次的全形式化分别记录。未把外部转述当作又一份证明 |
| 正十一边形五等分 | [上版参数表](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/6268c958b1847d7534e9d963d622cc59166c8469/five/mixed/未决区域.csv)留下 960 和 588 条记录。下文的两版外部题表均未判定此格 | [末两组](five/positive/证明.md)的投影、整数轨道递推、边界来源与归一化证书补完[定理 40](five/十一边形.md)的最后一步。修正接触条件并重估投影误差，见[校订说明](five/review/严谨复核.md) |
| 正十三边形五等分 | [上版](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/6268c958b1847d7534e9d963d622cc59166c8469/five/README.md)已有共用分类和部分排除。下文的两版外部题表均未判定此格 | [定理 41](five/十三边形.md)加入两个特殊角带的[方向判据](five/thirteen/等差角.md)，以及混合型的[顶点集合](five/thirteen/混合型.md)、[有向环](five/thirteen/整数步.md)和[连续参数检验](five/thirteen/计算说明.md) |
| 扇区分割 | [本项目两连通块公式](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/6268c958b1847d7534e9d963d622cc59166c8469/even6/sector/oddhalf.md)及[五格棋盘](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/6268c958b1847d7534e9d963d622cc59166c8469/octagon/sector/README.md)都已公开 | [12 个完整展开](concrete/sector_examples/README.md)新增逐份查看与坐标导出。按既有族的实例列出，不主张新解 |

[起始表](https://github.com/dtq1997/polygon-dissection/blob/cca097a75c1275f8a2d561c9a6cfe4070d8b05ca/table/table.zh-CN.svg)三格均未定。[更新的表](https://github.com/dtq1997/polygon-dissection/blob/90d3b09226c2cd14642e6bd63b04531fb8e2acf4/table/table.zh-CN.svg)把七边形标为本项目的待核反证稿，十一、十三边形仍未定。此表已收录本仓库的多项结果。比较时按来源追溯，避免把回链重复计算为在先成果。[外部欧拉函数稿](https://github.com/dtq1997/polygon-dissection/blob/90d3b09226c2cd14642e6bd63b04531fb8e2acf4/proofs/totient.md)也明确指回上版的六个正例，另给出本项目待解表中三个十二边形题号的充分条件，见[题表对照](baseline/README.md)。

**两个扇区族的关系。** [论坛第 8、9 楼](https://chaoli.club/index.php/12478/0)及 [dtq1997 的图例来源](https://github.com/dtq1997/polygon-dissection/blob/90d3b09226c2cd14642e6bd63b04531fb8e2acf4/gallery/SOURCES.md)记录了正 $2d$ 边形的 $3d$ 份构造。Analysis 的图以三角形和六边形组成一份。本项目奇数 $d$ 方案合并一对镜像，用的是对称四边形和六边形，承接 [triple-sides](https://github.com/dtq1997/polygon-dissection/blob/cca097a75c1275f8a2d561c9a6cfe4070d8b05ca/triple-sides/README.zh-CN.md)。正 $6a$ 边形的 $10a$ 份构造借鉴 [4454aa 的三格棋盘](https://github.com/4454aa/even-sided-regular-polygons-in-eight/blob/58164fb0e1e9445e7ec496ec8349800b1ea84c4a/proof/sector3.md)。[dtq1997 的另一套形式化](https://github.com/dtq1997/polygon-dissection/blob/90d3b09226c2cd14642e6bd63b04531fb8e2acf4/RegularDissection/README.md)注明本项目的旧稿，并说明两边所用三角阵列的边长和路径不同。

### 素数边全等分割猜想与原五分猜想

[本项目的五分猜想](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/fd1469c2ff08a2f87818a9af66350a460bdbe92e/CONJECTURE.md)固定 $k=5$。[yingqi-z20 提出的推广猜想](CONJECTURE.md)把否定判断推广到每一个整数 $k>4$ 和每一个素数 $p>k$，允许反射、不连通和孔洞。

- [dtq1997 的一般分类问题](https://github.com/dtq1997/polygon-dissection/blob/a9b9c12abca36a8688124c58022606ac1e5c1341/site/data/open_problems.json#L4-L10)涵盖所有 $(n,k)$，包括这里的素数边数。该处另列的不互素猜想只问 $\gcd(n,k)>1$ 是否充分。本猜想涉及的配对都互素。
- [小份数问题](https://github.com/dtq1997/polygon-dissection/blob/a9b9c12abca36a8688124c58022606ac1e5c1341/site/data/open_problems.json#L120-L128)询问五、六、七等分。其中还问，除三角形外，有没有边数为奇数且不被五整除的正多边形可以全等五分？否定回答将推出原五分猜想，但不能据此排除更多份数。[正七边形六等分](https://github.com/dtq1997/polygon-dissection/blob/a9b9c12abca36a8688124c58022606ac1e5c1341/site/data/open_problems.json#L347-L354)也已单独列为开放问题。
- [三、四等分结果](https://github.com/dtq1997/polygon-dissection/blob/a9b9c12abca36a8688124c58022606ac1e5c1341/README.zh-CN.md#L25-L30)确定了 $k=3,4$ 的答案。[本项目的保向障碍](oddsmall/orientation.zh.md)限制可用的运动，在允许反射的模型下仍需另证不可分。

本次补查了上述问题清单、[超理论坛讨论](https://chaoli.club/index.php/12478/0)、MathOverflow、相关论文和中英俄文网页，检索词包括“素数边”“份数小于边数”“五等分”“猜想”、`prime sides`、`fewer than n congruent parts` 和 `disconnected`。比对时区分了素数指边数还是份数，也核对了对连通性与反射的要求。例如 [Alexandersson 的问题](https://mathoverflow.net/questions/253494/subdivision-of-pentagon-into-six-congruent-pieces)要求正五边形分成六个连通部分，份数已超过边数。

本次检索未找到在同一模型下对整个 $4<k<p$ 区间作出相同预测的更早公开表述，也未查到可直接推出推广猜想的更强猜想。完整分类问题涵盖这一区间，提问本身未给出答案。署名记录向本项目提出猜想的人，不主张优先权。

### 代码与文字的有限比对

本轮用[新增比对脚本](audit/five_overlap.py)检查 `heptagon5/`、`five/`、`oddsmall/` 和 `concrete/sector_examples/` 的公开文件。固定对照集为下文四份历史压缩包，加上 [dtqnow.tar.gz](https://codeload.github.com/dtq1997/polygon-dissection/tar.gz/90d3b09226c2cd14642e6bd63b04531fb8e2acf4)。仍用全文摘要及连续六个非空行去空白后至少 150 字节的窗口。按文件对报告匹配次数，窗口可以重叠。可将五份压缩包置于同一目录，用 `python3 -B audit/five_overlap.py 归档目录` 复核[本次匹配明细](audit/five-overlap.txt)。

- 完全相同的文件为 Apache 许可证和工具链版本文件。文字窗口只在原先已发布的 20 个 `Hepta` 模块命中，分别与 dtq1997 两版各匹配 1,491 次。两版有相同来源，不能加总成独立证据。新增的五等分正文、核验程序和扇区页面未在此项筛查中发现匹配。阈值以下的相同代码、同构变换及数学思想不在此方法的判断能力内。
- [原工程许可](heptagon5/formal/LICENSE)、[改编声明](heptagon5/formal/NOTICE)及文件头均保留。`Partner` 的标记点提取改编自 `RegThree/Transfer`，`Face`、`Regular`、`Support` 保留基础几何。外部三等分工作的定义、端点法和相关源码归其原出处。原始清单覆盖 `NOTICE`，这些补充归属单独列在本页。

### 本轮检索边界

检索 GitHub 项目与代码、[论坛](https://chaoli.club/index.php/12478/0)、[题表网站](https://dtq1997.github.io/polygon-dissection/)、arXiv、公开论文和中英俄文网页。检索词包括正七、十一、十三边形的全等五分与五等分，`regular heptagon / undecagon / hendecagon / tridecagon`、`11-gon / 13-gon` 与 `five congruent parts`、`disconnected`、`Lean` 的组合，以及 `семиугольник`、`одиннадцатиугольник`、`тринадцатиугольник` 与 `пять равных частей` 等组合。仅要求等面积、拓扑圆盘、单个三角形或允许不同分量分别搬动的结果均须另作区分。例如 [Basit 和 Lángi](https://arxiv.org/abs/2109.14264)研究二、三块拓扑圆盘形拼块，[Kuyanov 的六边形构造](https://elementy.ru/nauchno-populyarnaya_biblioteka/437628/Delim_pravilnyy_shestiugolnik_na_ravnye_chasti)用的是另一母图。检索没有穷尽私人通信、未索引附件、社交平台及付费数据库，亦未逐条调查所有辅助引理的历史。

---

## 2026 年 12 月 27 日对照记录

以下保留[前版检索](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/6268c958b1847d7534e9d963d622cc59166c8469/PRIOR-ART.md)的范围、术语和数值。“本版新增”在这部分指 12 月 27 日第二次发布相对首版的增量。要复现当时的源文件数量和比对明细，请使用该提交的文件。

核查日期为 2026-12-27。**“新增”指相对[本仓库首版](https://github.com/yingqi-z20/congruent-polygon-dissections/tree/3aafb5bdf28d62e597892eff96509c83c35f427c)新增的材料。** 在下述对照范围内没有找到覆盖 24 个新增正例的独立在先证明。$(15,25)$ 已有公开提及，单独标出。七边形五等分、三角形七等分的两种限制与三值算法未定位到同范围的先行证明。文稿均待审，不能由此认证优先权。

核查分三层。先问此前是否已经证明这个 $(n,k)$ 可行，再问相同运动或相同原型是否公开过，最后检查方法与文字代码的来源。三者可能给出不同答案。已有方法能产生此前未列出的实例，新的坐标也可能只给出已知命题的另一种证明。

## 一　逐项对照

约定一整份由同一个等距变换搬动，允许不连通、反射和共边。对照的是[超理论坛的定义和进展](https://chaoli.club/index.php/12478)与 [dtq1997 的固定版本](https://github.com/dtq1997/polygon-dissection/tree/cca097a75c1275f8a2d561c9a6cfe4070d8b05ca)。逐格状态可用[脚本](baseline/README.md)重算。

### 新增的 24 个具体正例

下表格内的数字是份数，点开[逐项证据](证明目录.md)可核对题号、运动限制和数据。逐项跑了[题表和整除测试](baseline/check.py)，见[结果](audit/baseline.txt)。表中所有题号在上游固定版均为未定，且均未直接满足本节后列的几个常见充分条件。

| 边数 | 新收录的份数 | 在先记录与比较重点 |
|---:|---|---|
| 9 | 21、30 | 需与 9 边形 12 份的棋盘、首版 24 份的分层方案区分 |
| 14 | 18 | 不在 7 的倍数族内。与本项目仍在考察的 30 份分开记录 |
| 15 | 21、25、27 | **25 份已经公开提及**。早先的 12、20 份以及首版 40 份均为不同实例 |
| 16 | 20 | $20/4=5$ 不整除 16。证明另用有限分量 |
| 18 | 15、21、22 | 基线另有 30 份。此次的 15 份为保向构造 |
| 20 | 18、25、28 | 25 份为保向构造，28 份不满足 $7\mid20$ |
| 24 | 18、20、22、28、30 | 不由 12 的倍数族给出。20 份在本项目首版已有整数关系，尚无该完整存在性稿 |
| 30 | 16、18、21、22、25、27 | 分别核对 15 的倍数及 $4a$ 族。22 份还需检查单位权与删去的分量 |

[论坛第 15 楼](https://chaoli.club/index.php/12478)中 Libra 在介绍本项目时点名正十五边形 25 份，并给出本仓库链接。在此次更新前，[首版树](https://github.com/yingqi-z20/congruent-polygon-dissections/tree/3aafb5bdf28d62e597892eff96509c83c35f427c)未附该例的完整证明。故本版记录为“已提及，补入证明和证书”。该帖无法充当独立验证。其余 23 项在所查记录中未发现同题解答。并未为每个例子排除所有可能的变换、细分和未索引来源。

### 首版的六项对照

以下六项已在本项目首版公开，本次仅复核和整合。首版检索时，在列出的外部材料中没有找到同定义同题号的解答。

| 实例 | 直接比较 | 对已有族的检验 | 本项目中可对照的特征 |
|---|---|---|---|
| (10,14) | 题表未定。上游已有同母图的 [12 份](https://github.com/dtq1997/polygon-dissection/tree/cca097a75c1275f8a2d561c9a6cfe4070d8b05ca/decagon-12) | 14 既不整除 20，也不是 5 的倍数或 4 的倍数 | 10 个中心旋转像与平移后的 4 个像，795 行坐标 |
| (12,14) | 题表未定。上游有 [9 份](https://github.com/dtq1997/polygon-dissection/tree/cca097a75c1275f8a2d561c9a6cfe4070d8b05ca/dodecagon)，kermanx 有 [16 份](https://github.com/kermanx/regular-polygon-dissections/tree/b5f1b1c66081ce1ae2e5576de67c051e032a8951) | 14 既不整除 24，也不是 6 的倍数或 4 的倍数 | 8 个中心像与 6 个带平移的像，627 行坐标 |
| (9,24) | 题表未定。[4454aa](https://github.com/4454aa/even-sided-regular-polygons-in-eight/blob/58164fb0e1e9445e7ec496ec8349800b1ea84c4a/proof/proof.tex)讨论过九边形 **12** 份 | $24/4=6$ 不整除 9，24 也不是 9 的倍数 | 三层源区，6 加 18 个像，18 列有理权重 |
| (10,24) | 题表未定。同母图 12 份的公开构造没有附带对其原型的二等分 | 6 不整除 10，24 也不是 5 的倍数 | 内孔为削角二十边形，4 加 20 个像，20 列权重 |
| (15,40) | 份数超出题表。4454aa 文稿举有十五边形 12 与 20 份 | $40/4=10$ 不整除 15，40 也不是 15 的倍数 | 三层源区，10 加 30 个像，30 列权重 |
| (21,56) | 份数超过题表上限。另检索正二十一边形 56 份及 $8n/3$ 族 | $56/4=14$ 不整除 21，56 也不是 21 的倍数 | 三层源区，14 加 42 个像，42 列权重 |

这些整除测试只检查下述已知公式能否直接代入。已有 $k$ 等分不能自动倍增，因为还须把**该构造的一份**二等分。若能给出这种附加构造，也应列为更早解答的线索。

- 径向合并给出 $k\mid2n$。正偶数边形有 $n/2$ 的任意倍数。论坛第 2 楼还转述了 Kuyanov 对奇数边形的 $mnt^2$ 族，份数必为 $n$ 的倍数。参见[论坛更新](https://chaoli.club/index.php/12478)。他的 [Facebook 原帖](https://www.facebook.com/share/p/14yryF6RaSr/)本次未能直接读取，无法排除其中还有未被转述的实例。
- 论坛第 5、6 楼的 wan0201 和 4454aa 均报告了 $a\mid n$ 时的 $4a$ 份。这里核读了 [4454aa 的源稿](https://github.com/4454aa/even-sided-regular-polygons-in-eight/blob/58164fb0e1e9445e7ec496ec8349800b1ea84c4a/proof/proof.tex)和[扇区棋盘](https://github.com/4454aa/even-sided-regular-polygons-in-eight/blob/58164fb0e1e9445e7ec496ec8349800b1ea84c4a/proof/sector3.md)。第 8、9 楼还给出 $3n$、$3n/2$ 的相关构造。两表的 30 项均不直接落在这些族中。程序测试 $k\mid 2n$、$n\mid2k$ 以及 $4\mid k$ 且 $k/4\mid n$。第二式包括 $3n$ 与可取整数的 $3n/2$。
- [Basit 与 Lángi](https://arxiv.org/abs/2109.14264)要求拼块同胚于闭圆盘。[MathOverflow 的另一道题](https://mathoverflow.net/questions/407902)允许各小块分别配对。二者与整份可不连通且必须一起搬动的约定不同。把某个正多边形剪拼成另一个图形的最小片数，同样无法直接回答这里的问题。

## 二　其他结论的归属与保留意见

| 研究方向 | 已有材料 | 对本批工作的判断 |
|---|---|---|
| 正七边形五等分 | [RegThree](https://github.com/dtq1997/polygon-dissection/tree/cca097a75c1275f8a2d561c9a6cfe4070d8b05ca/RegThree)处理三份。[Basit 与 Lángi](https://arxiv.org/abs/2109.14264)研究二、三份拓扑圆盘形拼块。首版已有七边形保向障碍及部分阶数限制 | 新稿补充的是[伙伴两支的合并排除](oddsmall/分支总表.md)。三份的端点方法及下文所列复用代码归原出处。未见同模型的在先完整排除，整条反证仍需独立查验 |
| 正三角形七等分 | [论坛](https://chaoli.club/index.php/12478)讨论了该题。保向且特定有限阶的限制已在首版出现 | [保向任意实角](triangle7/direct.md)和[保持三方向](triangle7/mixed.md)是两项范围不同的加强。未找到相同范围的早期证明。都没有解决可任意翻面的原题 |
| 三值算法与例外上界 | 原题的实闭域枚举给出半判定。首版含充分大参数的几何充分条件 | [按对角线计数](decidability/每条对角线的例外上界.md)给出一个更具体的算法与漏报上界。素数计数、整除判据和实代数工具都有先例。未认定辅助估计为新方法 |
| 三等分、四等分 | [dtq1997 的三等分判据和普遍四等分](https://github.com/dtq1997/polygon-dissection/blob/cca097a75c1275f8a2d561c9a6cfe4070d8b05ca/README.zh-CN.md)已有公开 Lean 工程 | 本项目的再证明不计新解。四等分的[参数问题](decidability/奇数边形四等分的参数谱.md)和[见证规模](decidability/四等分的片数上界.md)沿用其指定运动与图论引理。原 Lean 工程并未验证这些推广 |
| 正三角形 $3m$ 份 | [Patrakeev 的 5 份](https://doi.org/10.4169/amer.math.monthly.124.6.547)，[2020 年的 10、15、30 份](https://kvantik.com/issue/pdf/2020-08.pdf#page=30)，[非连通版本讨论](https://math.stackexchange.com/questions/1838617)。[2020 年另一提问](https://math.stackexchange.com/questions/3629005)已提及 3 的倍数，所见回答给出径向和平方细分。基线已列 21 份 | 不把倍数陈述或这些特例认领为首创。可比较的内容在[两个棋盘的证明](triangle_more/result/证明.md)、[48 阶拼图](triangle_more/result/double/证明.md)与可查询的压缩证书。未定位到相同的通用证明 |
| 正六边形 $ts^2$ 份 | [Kuyanov 的 5、7 和偶数份](https://kvantik.com/issue/pdf/2025-05.pdf#page=10)，[SAT 项目](https://github.com/kuyanov/mathpuz-solver/tree/af5fbe3f1d1d77409af27975aac7d7d352e063c1/shape-dividing)，[Sicherman 的最小六边形汇编](https://sicherman.net/mhexagons/)及 [Knecht 的六格螺旋 OEIS A394447](https://oeis.org/A394447)。25 份在题表中已知 | 既有拼块和个别尺寸不计首创。要比较的是[固定环带递推与连通细分](hexagon/squares.zh.md)的全称结论。未查清所有拼块爱好者资料，优先权保留 |
| 正 $6a$ 边形 $10a$ 份 | 题表已列 $(6,10),(12,20),(18,30)$。五格棋盘直接受 4454aa 的[三格棋盘](https://github.com/4454aa/even-sided-regular-polygons-in-eight/blob/58164fb0e1e9445e7ec496ec8349800b1ea84c4a/proof/sector3.md)启发 | 可能的增量是统一构造和受限模型的分类。前三格不计新解 |
| 匹配与取整 | [可测化圆为方](https://doi.org/10.4007/annals.2017.185.2.6)、[Borel 化圆为方](https://arxiv.org/abs/1612.05833)、[Bowen、Kun、Sabok 的流取整](https://arxiv.org/abs/2212.03785)、[低复杂度剪拼](https://arxiv.org/abs/2601.19039)和 [OddFour](https://github.com/dtq1997/polygon-dissection/tree/cca097a75c1275f8a2d561c9a6cfe4070d8b05ca/OddFour)均为相关先例 | 图匹配、取整和轨道方法都有先例。此处须另审[引理 E](families/整数化.md)如何在指定边集上用有限多边形规则选流。一般 Borel 正则性本身不给出有限多边形分割 |
| 渐近范围与必要条件 | [RegThree 的角点和截距](https://github.com/dtq1997/polygon-dissection/tree/cca097a75c1275f8a2d561c9a6cfe4070d8b05ca/RegThree)、[Lev 与 Liu 的格平移剪拼](https://arxiv.org/abs/1804.09920)是相近工具 | 未定位到与[固定有理比](families/任意有理比例的素数幂.md)、[立方范围](octagon/flow/立方常数.md)、[两轨道主项](even6/两轨道的锐上界.md)、[直径分类](pent6/直径.md)相同范围的结论。这些是待审研究主张，未对每条引理分别主张原创 |
| 判定性 | [实闭域算法综述](https://arxiv.org/abs/1409.1534)、[TOPP 73](https://topp.openproblem.net/p73)及 [El-Khechen 等人的镜像二等分](https://cccg.ca/proceedings/2008/paper32.pdf)是直接背景。[Two Tiling is Undecidable](https://arxiv.org/abs/2506.11628)以两个给定拼块铺无限平面 | 有界片数归约和枚举是标准方法的应用。二等分须对照允许有限多边形并、原型不连通的版本。给定运动下的秩界、区域输入的归约和坐标域保持是待审推广。原题一般可判定性未解决 |

## 三　坐标、程序和文字的来源

[上游十边形核验器](https://github.com/dtq1997/polygon-dissection/blob/cca097a75c1275f8a2d561c9a6cfe4070d8b05ca/decagon-12/certificate.py)与[十二边形核验器](https://github.com/dtq1997/polygon-dissection/blob/cca097a75c1275f8a2d561c9a6cfe4070d8b05ca/dodecagon/verify.py)已使用二次域坐标、有向端点抵消与绕数。这里明确沿用这类数学方法，未将坐标编码和判据本身列为新发现。14 份的放置和原型可用[另写的三角剖分检查](concrete/crosscheck.py)交叉复核。它与 [4454aa 的十边形 8 份核验](https://github.com/4454aa/even-sided-regular-polygons-in-eight/tree/58164fb0e1e9445e7ec496ec8349800b1ea84c4a/decagon)同样使用包含、互斥和面积这一通用判据。

对四份 GitHub 源码归档做了可复现的有限比对。下表给出归档名及固定提交。将链接文件按第一列保存到同一目录，运行 `python3 audit/compare.py 归档目录`。脚本读取归档内的版本记录，在内存中比较，无需解压到工作区。

| 归档名 | 对照项目与版本 | 非空普通文件 | 纳入的连续文本窗口 |
|---|---|---:|---:|
| [dtq.tar.gz](https://codeload.github.com/dtq1997/polygon-dissection/tar.gz/cca097a75c1275f8a2d561c9a6cfe4070d8b05ca) | [dtq1997/polygon-dissection](https://github.com/dtq1997/polygon-dissection/tree/cca097a75c1275f8a2d561c9a6cfe4070d8b05ca) | 205 | 13,106 |
| [4454.tar.gz](https://codeload.github.com/4454aa/even-sided-regular-polygons-in-eight/tar.gz/58164fb0e1e9445e7ec496ec8349800b1ea84c4a) | [4454aa/even-sided-regular-polygons-in-eight](https://github.com/4454aa/even-sided-regular-polygons-in-eight/tree/58164fb0e1e9445e7ec496ec8349800b1ea84c4a) | 24 | 1,043 |
| [kermanx.tar.gz](https://codeload.github.com/kermanx/regular-polygon-dissections/tar.gz/b5f1b1c66081ce1ae2e5576de67c051e032a8951) | [kermanx/regular-polygon-dissections](https://github.com/kermanx/regular-polygon-dissections/tree/b5f1b1c66081ce1ae2e5576de67c051e032a8951) | 172 | 14,799 |
| [kuyanov.tar.gz](https://codeload.github.com/kuyanov/mathpuz-solver/tar.gz/af5fbe3f1d1d77409af27975aac7d7d352e063c1) | [kuyanov/mathpuz-solver](https://github.com/kuyanov/mathpuz-solver/tree/af5fbe3f1d1d77409af27975aac7d7d352e063c1) | 933 | 510 |

[比对程序](audit/compare.py)对研究目录内的非空文件作整文件 SHA-256 比较。对指定源码、Markdown、TeX 和 HTML 等文本，另取连续六个非空行，去掉行内空白后按换行拼接，长度至少 150 字节才比对。对照方共 1,334 个非空文件、29,458 个文本窗口。范围、后缀和阈值都写在脚本中。原始大表、图像和压缩数据只参加整文件比较。整理脚本、首页和审阅日志不在研究目录比对范围内。

**本版存在明确的代码复用。** [比对记录](audit/comparison.txt)显示，与 dtq1997 版本完全相同的两个文件是 `LICENSE` 和 `lean-toolchain`。另命中 1,491 个上游文本窗口，全部对应本地 `heptagon5/formal/Hepta/*.lean`。主要来自 RegThree，另有与 OddFour 和 Palomar 共享的基础定义。窗口相互重叠，一个窗口可能对应多处，不能解释成行数或原创比例。其余三份归档在这两种测试中都没有命中。

核对了命中的模块头与 [NOTICE](heptagon5/formal/NOTICE)，保留了[原许可](heptagon5/formal/LICENSE)和改写说明。例如 `Partner` 使用 `RegThree/Transfer` 的标记点论证，`Kernel` 将 `Mass` 与 `Endpoint` 中的思路推广到五项。复用的几何、定义与源代码均不作为本项目首创。上游三等分工程也没有为本项目的五等分否定结论背书。

这种筛查检不出改写、变量重命名、零散复用、不同坐标系下同构的分割，也不能揭示模型训练资料的来源。文稿按照数学关系注明借鉴，不能用未命中来推断独立创作。

## 四　检索边界与更正

检索了 GitHub 的项目、说明和公开题表，超理论坛讨论，arXiv 与公开网页检索，以及 MathOverflow、Math Stack Exchange、俄文科普和拼块资料。使用的查询组合包括具体边数与份数的中英文和俄文写法、`regular polygon congruent parts disconnected`、`equilateral triangle multiples of 3`、`crook hexiamond regular hexagons`、`rounding Borel flows`、`congruent polygon partition decidability`、`Куянов правильный многоугольник равные части`。复查时又组合查询了 `regular heptagon five congruent disconnected parts`、`equilateral triangle seven pieces orientation preserving`、`正多边形 等分 密度一 可判定性`、`правильный семиугольник пять равных частей`，并按上表边数、份数查找项目说明、论坛与公开论文。逐格可复现的是固定题表比较、初等族筛查和四份源码归档比对。公开搜索会随收录范围和时间变化。

这次没有覆盖所有付费数据库、未索引附件、社交平台、私人通信和同期未发表结果。对附录中的局部排除与计算引理只作了专题级检索。找到更早的例子时，请在 [Issues](https://github.com/yingqi-z20/congruent-polygon-dissections/issues) 给出链接、日期、允许的运动、原型定义及对应命题。明确在先的结果应改列为复现、替代证明或推广。
