# 题表核对

[在先工作与原创性核查](../PRIOR-ART.md) · [项目首页](../README.md)

对照 [dtq1997/polygon-dissection 的中文表](https://github.com/dtq1997/polygon-dissection/blob/cca097a75c1275f8a2d561c9a6cfe4070d8b05ca/table/table.zh-CN.svg)及[超理论坛原帖](https://chaoli.club/index.php/12478)。2026-12-27 查到的表文件与研究开始时使用的版本相同。这里不修改上游的判定，也不重发上游图稿。

| 项目 | 值 |
|---|---|
| 提交 | `cca097a75c1275f8a2d561c9a6cfe4070d8b05ca` |
| SVG 的 Git blob | `c859a04a72deb1e0c33f639639690d198c031b4d` |
| 有效范围 | 边数 3 至 30，份数 1 至 30，共 840 格 |
| 标记计数 | `yes` 225，`special` 56，`no` 17，`unknown` 542 |
| `unknown` 中本项目给出完整坐标 | (10,14)、(12,14) |
| `unknown` 中本项目给出存在性论证 | 31 项，含本次完成 [Lean 证明的九边形 24 等分](../existence/README.md)和 30 项研究稿，见[证明目录](../证明目录.md) |
| `unknown` 中本项目给出 Lean 反证 | [(7,5)](../heptagon5/README.md) |
| `unknown` 中本项目给出计算机辅助反证稿 | [(11,5)](../five/十一边形.md)、[(13,5)](../five/十三边形.md)、[(17,5)](../five/十七边形.md)，仍待审阅 |
| `unknown` 中本项目暂列待解 | 505 项，其中 27 项有专项记录 |
| 超出范围 | (15,40)、(21,56) 为正例，(6,37) 未解决 |

[initial.csv](initial.csv) 为固定版本的格子状态表，来自 dtq1997/polygon-dissection。只保留题号和状态。[proofs.csv](proofs.csv) 列出 35 项正面稿件的入口和检查脚本。`direct` 表示该构造仅需保向运动，`all` 允许反射。关于再利用的来源，见[许可文本](../heptagon5/formal/LICENSE)与[在先工作](../PRIOR-ART.md)。论坛中已提及 $(15,25)$。

这里的“未定”只说明该版本的格子标记。上游的[项目许可](https://github.com/dtq1997/polygon-dissection/blob/cca097a75c1275f8a2d561c9a6cfe4070d8b05ca/LICENSE)适用于上游文件。

## 2026 年 12 月 31 日对照

逐格核对 [dtq1997 公开 SVG](https://github.com/dtq1997/polygon-dissection/blob/7d051b8f42f3624cbc310ce7bf584a1732cc9031/table/table.zh-CN.svg)，Git blob 为 `96ddad37180075f2db1ea8dacfc6ecaba7aea1e0`。在本项目的 505 格待解题中，407 格在该快照仍未定，97 格带待核可分标记，另 1 格 $(19,5)$ 带待核不可分标记，引用本项目上一版。$(23,5),(29,5),(3,7)$ 均在前 407 格内。

97 格中有 96 格满足 $\gcd(n,k)>1$，另 1 格为 $(5,6)$。这只是对本次交集的描述。它包含下文三格，不能重复相加。在[题表](../题表.csv)中只标出候选，保留原来的项目状态和专项进展。没有将外部候选列为本项目成果。上游回引本项目的记录也不能算作独立证明。

可下载[固定版本](https://raw.githubusercontent.com/dtq1997/polygon-dissection/7d051b8f42f3624cbc310ce7bf584a1732cc9031/table/table.zh-CN.svg)并在仓库根目录执行 `python3 -B audit/table31.py table.zh-CN.svg`。该[程序](../audit/table31.py)核对摘要、全部 900 个单元格的坐标、待解标记集合及几条回引。起始表只取 $3\le n\le30$。

## 12 月 30 日发布时的对照（旧快照）

[上游新版 SVG](https://github.com/dtq1997/polygon-dissection/blob/8e810ecad860ca72449ed6d233bb2cb40adda761/table/table.zh-CN.svg) 的 Git blob 为 `73016568dca0075764be05296611c002c91f7551`。上游已引用本项目七、十一、十三、十七边形五分的工作。五个新增正例与 $(19,5)$ 仍为未定。为让各次发布可比，保留本页起始表的 542 个题号。分项计数为 $2+31+1+3+505=542$。

本项目暂列待解的 505 格中，有三格在上游新版标为 `case-plus`，即 $(12,15),(12,21),(12,27)$。对这三题，$g=\gcd(12,k)=3$ 为奇素数，$k/g$ 分别为 $5,7,9$，均非四的倍数，且 $\varphi(12)=4=2\varphi(6)$。它们满足[外部证明稿](https://github.com/dtq1997/polygon-dissection/blob/8e810ecad860ca72449ed6d233bb2cb40adda761/proofs/totient.md)的相应条件。这里核对了题号和参数，未独立验证该稿的全部证明。三格已标出外部来源，未计入本项目正例。505 是项目内工作清单的长度，不能直接当作目前全领域的开放题数。

## 复查

下载[固定版本 SVG 原文件](https://raw.githubusercontent.com/dtq1997/polygon-dissection/cca097a75c1275f8a2d561c9a6cfe4070d8b05ca/table/table.zh-CN.svg)，在本仓库根目录执行以下命令。第二个参数指定新建 CSV 的位置。

```sh
python3 baseline/import_table.py table.zh-CN.svg table.csv
python3 baseline/check.py table.csv
```

[解析器](import_table.py)读取 `data-n`、`data-k` 和 `href`，对每个格子检查范围、唯一性和标记。还会打印 Git blob，便于分辨表的版本。发布前把解析出的 840 行与研究起点的 CSV 逐字节比较，完全相同。[复查脚本](check.py)另外核对范围、分布、35 个正面题号、四项五等分、6 个已知对照项、常见整除族和未解清单。[历史输出](../audit/baseline.txt)记录的是 2026-12-27 的状态。本版统计可在[发布记录](../audit/progress-records.txt)中查看。
