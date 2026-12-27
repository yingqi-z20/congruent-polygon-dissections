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
| `unknown` 中本项目给出存在性论证 | 26 项，其中新增 24 项，见[证明目录](../证明目录.md) |
| `unknown` 中本项目给出不可能性证明稿 | (7,5)，仍待审阅 |
| `unknown` 中仍未解决 | 513 项，其中 32 项有专项记录 |
| 超出范围 | (15,40)、(21,56) 为正例，(6,37) 未解决 |

[initial.csv](initial.csv) 为固定版本的格子状态表，来自 dtq1997/polygon-dissection。只保留题号和状态。[proofs.csv](proofs.csv) 列出 30 项正面稿件的入口和检查脚本。`direct` 表示该构造仅需保向运动，`all` 允许反射。关于再利用的来源，见[许可文本](../heptagon5/formal/LICENSE)与[在先工作](../PRIOR-ART.md)。论坛中已提及 $(15,25)$。

这里的“未定”只说明该版本的格子标记。上游的[项目许可](https://github.com/dtq1997/polygon-dissection/blob/cca097a75c1275f8a2d561c9a6cfe4070d8b05ca/LICENSE)适用于上游文件。

## 复查

下载[固定版本 SVG 原文件](https://raw.githubusercontent.com/dtq1997/polygon-dissection/cca097a75c1275f8a2d561c9a6cfe4070d8b05ca/table/table.zh-CN.svg)，在本仓库根目录执行以下命令。第二个参数指定新建 CSV 的位置。

```sh
python3 baseline/import_table.py table.zh-CN.svg table.csv
python3 baseline/check.py table.csv
```

[解析器](import_table.py)读取 `data-n`、`data-k` 和 `href`，对每个格子检查范围、唯一性和标记。还会打印 Git blob，便于分辨表的版本。发布前把解析出的 840 行与研究起点的 CSV 逐字节比较，完全相同。[复查脚本](check.py)另外核对范围、分布、30 个正面题号、七边形、6 个已知对照项、常见整除族和未解清单。固定版的[检查输出](../audit/baseline.txt)可直接对照。
