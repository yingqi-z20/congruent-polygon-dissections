# 正多边形的全等分割

[English](README.en.md) · [八页图文导读](output/pdf/正多边形等分研究导读.pdf) · [逐题证明](证明目录.md) · [未解问题](未解问题.md) · [复核记录](VERIFICATION.md) · [原创性核查](PRIOR-ART.md)

**正 $n$ 边形能否分成 $k$ 个全等部分？** 每份由有限个有内部的闭多边形组成，可以有孔，也可以不连通。同一份的所有小块必须一起移动，允许旋转、平移和整体反射。各份的内部两两不交，合起来恰好覆盖母图，允许共边。

## 2026 年 12 月 31 日更新

**[勘误](families/勘误.md)**　上一版在两阶构造的尾项少计了边数。短区间的充分门槛从 32768 调到 **42500**，连续份数的[下端改为分段值](families/扩展/README.md)。四处只允许保向运动的构造也补写了等阶论证。两项修订仍需独立审阅。

| 进展 | 已核验的范围 |
|---|---|
| [正九边形 24 等分](existence/README.md) | [Lean 主定理](existence/Existence/Nine.lean)证明存在同一多边形原型的 24 个全等像，恰好覆盖母图且内部两两不交。允许反射，未列出原型的全部顶点 |
| [保向整除族](existence/Existence/Direct.lean) | 正 $2d$ 边形可只用旋转和平移全等分成 $td$ 份，$d\ge2,\ t\ge1$。这是已有可分结论的保向形式化 |
| [整数化引理 E 与精确配平](integerization/README.md) | Lean 证明了带假设的有限局部规则以及从证书到多边形分割的通用步骤。除九边形 24 等分外，另 32 项存在性稿仍须逐题提供并核对[接口所需的输入](families/形式化评估/README.md) |
| [正多边形几何](formal/README.md) | Lean 已证明保留直径的充要条件、若干六等分的反射必要性、纯平移分类及多个构造，包括[十、十二边形十四等分](formal/Poly/Coordinates.lean) |
| [原型的最小三角片数](formal/TrianglePieces/README.md) | 给出一般下界，并在 $k\mid 2n$ 时证明最小值。$k\ge3$ 且 $k\mid2n$ 时恰为 $\lceil n/k\rceil$ |
| [素数边五分](five/prime/README.md)与[正三角形七分](triangle7/general/README.md) | 补入正二十三、二十九边形反证初稿及一般朝向的限制。项目待解数仍为 **505** |

[本次发布](https://github.com/yingqi-z20/congruent-polygon-dissections/releases/tag/progress-2026-12-31) · [几何与片数源码包](https://github.com/yingqi-z20/congruent-polygon-dissections/releases/download/progress-2026-12-31/poly-lean.zip) · [整数化源码包](https://github.com/yingqi-z20/congruent-polygon-dissections/releases/download/progress-2026-12-31/integerization-lean.zip) · [九边形与保向族源码包](https://github.com/yingqi-z20/congruent-polygon-dissections/releases/download/progress-2026-12-31/existence-lean.zip) · [附件摘要](audit/release31.sha256)

## 2026 年 12 月 30 日更新

[上次发布](https://github.com/yingqi-z20/congruent-polygon-dissections/releases/tag/progress-2026-12-30)增加五项**可分的计算机辅助证明稿**。两套程序核验了 7,091,731 个凸室的权重和相应路径。这里的凸室用于证明存在性。实际分割的各份尚未展开成完整的顶点表。

| 正多边形 | 新增可行份数 | 运动与核验 |
|---|---|---|
| 十边形 | [16](hexagon/ten16/证明.md)、[18](hexagon/ten18/证明.md)、[28](hexagon/ten28/证明.md) | 16 份仅用旋转和平移。另两题允许反射 |
| 十五边形 | [16](hexagon/fifteen16/证明.md) | 允许反射，沿 2,571 条闭走调权 |
| 三十边形 | [26](hexagon/thirty26/证明.md) | 允许反射，沿 123,460 条闭走调权 |

[复算与网格下载](复核记录/续研/README.md) · [第二套检查程序](hexagon/crosscheck/README.md) · [从权重到分割的共同引理](families/README.md)

[无穷族扩展稿](families/扩展/README.md)给出对每个正整数 $d$ 和每个整数 $a\ge3800$，正 $da$ 边形都可分成 $3a$ 份或 $6a$ 份。三倍情形只需保向运动。另有[修订后的连续区间](families/勘误.md)，部分区间接用 [dtq1997 的在先结果](PRIOR-ART.md)。一般论证仍待审阅。

## 五等分的证据

| 五等分 | 结论与证据 | 阅读入口 |
|---|---|---|
| **正七边形** | **不可分，Lean 4 已证明**。总定理 `Hepta.not_five : ¬ Hepta.Five 7` 覆盖旋转和反射两支。另有[基础归约及全部 22 个角带的重放记录](heptagon5/checkpoint/replay/README.md) | [20 页图解](output/pdf/正七边形全等五分不可行的形式化证明.pdf) · [总定理](heptagon5/formal/Hepta/DualAll.lean) · [题意展开](heptagon5/formal/GoalCheck.lean) · [复核报告](heptagon5/核验记录.md) |
| **正十一边形** | **不可分的计算机辅助证明稿**。正中心最后两组的 960 和 588 条角域记录已全部排除 | [定理 40](five/十一边形.md) · [146 页合编本](output/pdf/正十一边形的全等五分.pdf) · [校订](five/review/严谨复核.md) · [逐行表](five/positive/logs/trace.tsv) |
| **正十三边形** | **不可分的计算机辅助证明稿**。等差角 1,120 带和混合型 30 组、188 个顶点集合已全部排除 | [定理 41](five/十三边形.md) · [108 页合编本](output/pdf/正十三边形的全等五分.pdf) · [核验范围](five/thirteen/复核说明.md) · [八轮记录](复核记录/十三边形/mixed/summary.txt) |
| **正十七边形** | **不可分的计算机辅助证明稿**。通过项目内独立复核，仍待外部审阅 | [主稿](five/十七边形.md) · [独立复核](five/seventeen/独立复核.md) · [复算记录](复核记录/十七边形/独立复核/README.md) · [早期 PDF](output/pdf/正十七边形的全等五分-初稿.pdf) |
| **正十九边形** | **反证初稿，仍列待解**。末轮 435 条记录、617 个方向带均有排除记录，尚需复核全部归约与程序 | [主稿](five/十九边形.md) · [末轮](five/nineteen/末轮.md) · [重放](复核记录/十九边形/README.md) · [20 组局部方程](audit/nineteen_smt.py) |
| **正二十三边形** | **反证初稿，仍列待解**。重放混合型末轮 300 条记录、402 个方向带，未决数为零 | [主稿](five/二十三边形.md) · [分支复核](复核记录/二十三边形/README.md) |
| **正二十九边形** | **反证初稿，仍列待解**。三阶末段已有记录，重放混合型末轮 110 条记录、154 个方向带，未决数为零 | [主稿](five/二十九边形.md) · [分支复核](复核记录/二十九边形/README.md) |
| **正九边形** | **仍未解**。两种指定放置能使覆盖率任意接近 1，尚未给出精确覆盖 | [进展](five/nine/README.md) · [复核](five/nine/复核.md) · [条带构造](five/nine/positive/条带构造.md) |

七边形的 [84 页详解](output/pdf/正七边形全等五分的证明详解.pdf)可按[声明索引](heptagon5/manuscript/details/声明索引.md)查到 Lean 源文件。另有[较早的 97 页重写版](output/pdf/正七边形全等五分不可行的形式化证明（重写版）.pdf)。十一、十三、十七边形的稿件均待外部审阅。十一边形有[局部 Lean 引理](five/positive/formal/README.md)。这三题的全部反证尚未形式化。

七边形有 [Palomar 送审快照](https://github.com/yingqi-z20/congruent-polygon-dissections/tree/5b7b0d70c8bed9accc2fa10fe96648650fafbba4)和[公开核验流程](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/52539934382)。送审流程因超时结束，未获认证。本次核对七边形的清单与既有重放记录，没有重编七边形全部分支。各题的复算范围、抽查及尚未核实的步骤见[发布复核](VERIFICATION.md)。[在先工作](PRIOR-ART.md)区分已有方法、代码复用和本版增量，不主张优先权。

## 素数边正多边形的全等分割猜想

**[推广猜想（yingqi-z20）](CONJECTURE.md)**　对每个素数 $p\ge5$，正 $p$ 边形全等分割的可行份数中，小于 $p$ 的恰有 $1,2,4$。换言之，对任意整数 $k>4$ 和素数 $p>k$，正 $p$ 边形都不能全等 $k$ 分。这里同样允许反射、孔洞和不连通。

[原五分猜想](CONJECTURE.md#原五分猜想)是 $k=5$ 的特例。推广版还预言正七边形不能全等六分，这一题仍开放。[七边形六分](heptagon6/README.md)现有必要条件。两条猜想均未获一般证明。详见[与已有公开问题的关系](CONJECTURE.md#与已有公开问题的关系)。

[素数边五分的阶段记录](five/prime/阶段记录.md)包括 $p\ge11$ 的旋转伙伴排除、$p\ge23$ 的共同实中心保向非等差角排除，以及充分大素数下混合型的三个角间距下界。后者还没有显式阈值。进一步的[三阶、六阶和混合型限制](five/prime/README.md)各有附加条件，猜想仍开放。

## 可直接查看的分割

下面两个例子都恰有 **14 份**。同色的所有小块合在一起才是一份。

![正十边形和正十二边形各分成 14 份，同色区域组成同一份。](concrete/fourteen.svg)

[正十边形的坐标与证明](concrete/10-14/README.md) · [正十二边形的坐标与证明](concrete/12-14/README.md) · [另 12 个扇区实例](concrete/sector_examples/README.md) · [下载项目 ZIP](https://github.com/yingqi-z20/congruent-polygon-dissections/archive/refs/heads/main.zip)

解压后打开 `题表.html` 查题，或打开 `concrete/sector_examples/index.html` 逐份查看新收录的 12 个分割，导出精确坐标。这 12 例是已有两族构造的展开，不增加[正面清单](baseline/proofs.csv)的题数。两张十四等分图分别位于 `concrete/10-14/index.html` 和 `concrete/12-14/index.html`。

## 怎样读题表

[固定基线](baseline/README.md)含 $3\le n\le30,\ 1\le k\le30$ 的 840 格。沿用其中 298 项记录。原未定的 542 格中，本项目有 **2 项全坐标、1 项 Lean 存在性证明、30 项存在性证明稿、1 项 Lean 反证、3 项计算机辅助反证稿**，还余 [505 格](待解.csv)，其中 [27 格有专项研究记录](未解问题.md)。这里统计本项目的进展。[上游另标](baseline/README.md)的 97 项可分候选已在[题表](题表.csv)注明，另有一项不可分候选引用本项目十九边形初稿。

另两项正例 $(15,40),(21,56)$ 在表外，正面清单共 35 题。其中 32 项存在性稿的[路径、权重与应用推导](families/README.md)仍需审阅。[正三角形七等分](triangle7/交接.md)的一般情形与[只输入边数、份数的判定问题](decidability/README.md)仍开放。更多内容见[成果导读](RESULTS.md)和[专题索引](INDEX.md)。

## 检查归档

[12 月 30 日附件](https://github.com/yingqi-z20/congruent-polygon-dissections/releases/tag/progress-2026-12-30)包括五个正例的独立复算包、九边形五分资料包、八边形十分的 117 棵分支树和 SHA-256 清单。源码包单独下载即可查题。复算新增正例与两列分支树前，按[恢复说明](复核记录/续研/README.md)补入数据。

[12 月 29 日续版附件](https://github.com/yingqi-z20/congruent-polygon-dissections/releases/tag/five-17-2026-12-29)含十七边形复算包、七边形复核合订本和两份阅读版 PDF。[前版附件](https://github.com/yingqi-z20/congruent-polygon-dissections/releases/tag/five-2026-12-29)提供十一、十三边形的原始分割树和七边形的另一套压缩证书。主仓库已包含七边形的完整 Lean 源码。

在仓库根目录运行下列命令。前四条仅用 Python 3.10 以上标准库核对源码清单、记录、表格、网页数据及分带范围。最后一条核对仓库文件摘要。完整重建方法见[七边形](heptagon5/README.md)、[十一边形](复核记录/十一边形/README.md)、[十三边形](复核记录/十三边形/README.md)与[十七边形](复核记录/十七边形/README.md)。

~~~sh
python3 -B audit/records.py
python3 -B audit/progress.py
python3 -B audit/prime31.py
python3 -B audit/tail_check.py
shasum -a 256 -c SHA256SUMS
~~~

多名 OpenAI Codex Agent 参与探索、撰写、整理和复核。发布账号负责托管，不指定个人论文作者。所有稿件均未经同行评审。引用时请注明提交号、文件和证据类型。欢迎在 [Issues](https://github.com/yingqi-z20/congruent-polygon-dissections/issues) 提供更早出处、反例或复查意见。
