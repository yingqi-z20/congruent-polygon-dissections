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
| `unknown` 中本项目给出存在性论证 | (9,24)、(10,24) |
| 超出范围 | (15,40)、(21,56) |

这里的“未定”只说明该版本的格子标记。上游的[项目许可](https://github.com/dtq1997/polygon-dissection/blob/cca097a75c1275f8a2d561c9a6cfe4070d8b05ca/LICENSE)适用于上游文件。

## 复查

下载[固定版本 SVG 原文件](https://raw.githubusercontent.com/dtq1997/polygon-dissection/cca097a75c1275f8a2d561c9a6cfe4070d8b05ca/table/table.zh-CN.svg)，在本仓库根目录执行以下命令。第二个参数指定新建 CSV 的位置。

```sh
python3 baseline/import_table.py table.zh-CN.svg table.csv
python3 baseline/check.py table.csv
```

[解析器](import_table.py)读取 `data-n`、`data-k` 和 `href`，对每个格子检查范围、唯一性和标记。还会打印 Git blob，便于分辨表的版本。发布前把解析出的 840 行与研究起点的 CSV 逐字节比较，完全相同。[复查脚本](check.py)另外核对范围、分布、六个目标及几个已知对照项。
