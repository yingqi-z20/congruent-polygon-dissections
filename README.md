# 正多边形的全等分割

[English](README.en.md) · [八页图文导读](output/pdf/正多边形等分研究导读.pdf) · [逐题证明](证明目录.md) · [未解问题](未解问题.md) · [复核记录](VERIFICATION.md) · [原创性核查](PRIOR-ART.md)

**正 $n$ 边形能否分成 $k$ 个全等部分？** 每份由有限个有内部的闭多边形组成，可以有孔，也可以不连通。同一份的所有小块必须一起移动，允许旋转、平移和整体反射。各份的内部两两不交，合起来恰好覆盖母图，允许共边。

## 2026 年 12 月 29 日更新

本次[发布](https://github.com/yingqi-z20/congruent-polygon-dissections/releases/tag/five-17-2026-12-29)收录**正十七边形全等五分的反证初稿**，补齐**正七边形全部 22 个角带的分支重放记录**。十七边形的计算已无未决项，仍须核实从几何问题到有限检验的每一步，暂留在[未解清单](未解问题.md)。

| 五等分 | 结论与证据 | 阅读入口 |
|---|---|---|
| **正七边形** | **不可分，Lean 4 已证明**。总定理 `Hepta.not_five : ¬ Hepta.Five 7` 覆盖旋转和反射两支。另有[基础归约及全部 22 个角带的重放记录](heptagon5/checkpoint/replay/README.md) | [20 页图解](output/pdf/正七边形全等五分不可行的形式化证明.pdf) · [总定理](heptagon5/formal/Hepta/DualAll.lean) · [题意展开](heptagon5/formal/GoalCheck.lean) · [复核报告](heptagon5/核验记录.md) |
| **正十一边形** | **不可分的计算机辅助证明稿**。正中心最后两组的 960 和 588 条角域记录已全部排除 | [定理 40](five/十一边形.md) · [146 页合编本](output/pdf/正十一边形的全等五分.pdf) · [校订](five/review/严谨复核.md) · [逐行表](five/positive/logs/trace.tsv) |
| **正十三边形** | **不可分的计算机辅助证明稿**。等差角 1,120 带和混合型 30 组、188 个顶点集合已全部排除 | [定理 41](five/十三边形.md) · [108 页合编本](output/pdf/正十三边形的全等五分.pdf) · [核验范围](five/thirteen/复核说明.md) · [八轮记录](复核记录/十三边形/mixed/summary.txt) |
| **正十七边形** | **待核初稿，未计为已解**。混合型第 7 轮的 3,272 条记录中，3,266 条直接排除，6 条经细分排除 | [主稿](five/十七边形.md) · [15 页阅读版](output/pdf/正十七边形的全等五分-初稿.pdf) · [末段判据](five/seventeen/缩减.md) · [复算记录](复核记录/十七边形/README.md) |

七边形的 [84 页详解](output/pdf/正七边形全等五分的证明详解.pdf)可按[声明索引](heptagon5/manuscript/details/声明索引.md)查到 Lean 源文件。另有[较早的 97 页重写版](output/pdf/正七边形全等五分不可行的形式化证明（重写版）.pdf)。十一、十三边形的两份稿件均待独立审阅。十一边形有[局部 Lean 引理](five/positive/formal/README.md)。这两题的全部反证尚未形式化。

本次核对七边形的源码和重放证据，未重新编译 Lean。对十七边形，重算了代数、旋转、三阶、保向非等差型、混合型初始域和末段，抽查了等差角与六阶实位移，并用 Z3 另行检验 27 组局部矛盾。哪些步骤还依赖原始运行，见[发布复核](VERIFICATION.md)。[在先工作](PRIOR-ART.md)列出已有方法、代码复用和外部引用，不主张优先权。

## 素数边正多边形的全等分割猜想

**[推广猜想（yingqi-z20）](CONJECTURE.md)**　对每个素数 $p\ge5$，正 $p$ 边形全等分割的可行份数中，小于 $p$ 的恰有 $1,2,4$。换言之，对任意整数 $k>4$ 和素数 $p>k$，正 $p$ 边形都不能全等 $k$ 分。这里同样允许反射、孔洞和不连通。

[原五分猜想](CONJECTURE.md#原五分猜想)是 $k=5$ 的特例。推广版还预言正七边形不能全等六分，这一题仍开放。两条猜想均未获一般证明。详见[与已有公开问题的关系](CONJECTURE.md#与已有公开问题的关系)。

## 可直接查看的分割

下面两个例子都恰有 **14 份**。同色的所有小块合在一起才是一份。

![正十边形和正十二边形各分成 14 份，同色区域组成同一份。](concrete/fourteen.svg)

[正十边形的坐标与证明](concrete/10-14/README.md) · [正十二边形的坐标与证明](concrete/12-14/README.md) · [另 12 个扇区实例](concrete/sector_examples/README.md) · [下载项目 ZIP](https://github.com/yingqi-z20/congruent-polygon-dissections/archive/refs/heads/main.zip)

解压后打开 `题表.html` 查题，或打开 `concrete/sector_examples/index.html` 逐份查看新收录的 12 个分割，导出精确坐标。这 12 例是已有两族构造的展开，不增加[正面清单](baseline/proofs.csv)的题数。两张十四等分图分别位于 `concrete/10-14/index.html` 和 `concrete/12-14/index.html`。

## 怎样读题表

[固定基线](baseline/README.md)含 $3\le n\le30,\ 1\le k\le30$ 的 840 格。沿用其中 298 项记录。原未定的 542 格中，本项目有 **2 项全坐标、26 项存在性证明稿、1 项 Lean 反证、2 项计算机辅助反证稿**，还余 [511 格](待解.csv)，其中 [30 格有专项研究记录](未解问题.md)。这里统计本项目的进展。外部已另有正十二边形分 15、21、27 份的证明稿，已在[题表](题表.csv)标明出处。

另两项正例 $(15,40),(21,56)$ 在表外，正面清单共 30 题。28 项存在性证明仍依赖[整数化引理和相关推导](families/README.md)。[正三角形七等分](triangle7/交接.md)的一般情形与[只输入边数、份数的判定问题](decidability/README.md)仍开放。更多内容见[成果导读](RESULTS.md)和[专题索引](INDEX.md)。

## 检查归档

[本版附件](https://github.com/yingqi-z20/congruent-polygon-dissections/releases/tag/five-17-2026-12-29)含十七边形复算包、七边形复核合订本和两份阅读版 PDF。[前版附件](https://github.com/yingqi-z20/congruent-polygon-dissections/releases/tag/five-2026-12-29)提供十一、十三边形的原始分割树和七边形的另一套压缩证书。主仓库已包含七边形的完整 Lean 源码。

在仓库根目录运行下列命令。第一条仅用 Python 3.10 以上标准库对读源码、记录、表格和网页数据。第二条核对文件摘要。完整重建方法见[七边形](heptagon5/README.md)、[十一边形](复核记录/十一边形/README.md)、[十三边形](复核记录/十三边形/README.md)与[十七边形](复核记录/十七边形/README.md)。

~~~sh
python3 -B audit/records.py
shasum -a 256 -c SHA256SUMS
~~~

多名 OpenAI Codex Agent 参与探索、撰写、整理和复核。发布账号负责托管，不指定个人论文作者。所有稿件均未经同行评审。引用时请注明提交号、文件和证据类型。欢迎在 [Issues](https://github.com/yingqi-z20/congruent-polygon-dissections/issues) 提供更早出处、反例或复查意见。
