# 正十七边形五等分的独立复核记录

2026 年 12 月 29 日　[复核意见与推导](../../../five/seventeen/独立复核.md) · [原计算](../README.md) · [主稿](../../../five/十七边形.md)

## 复算与交叉检查

本目录保留本次的结果和计数。原始计算仍在上一级目录。程序从项目根目录运行。共同代数脚本用 Python 3.12.16 和[项目依赖](../../../five/thirteen/requirements.txt)，其余脚本用 Python 3.14.7，局部方程另用 Python 3.13.18 与 `z3-solver` 4.15.4。编译器为 Apple Clang 21.0.0，使用 C++17 和有符号 128 位整数。

| 证据 | 复核范围 | 本次输出 |
|---|---|---|
| 共同计算 | 九个脚本、专用常数、旋转伙伴、三阶分组和保向非等差从头重放，另从第 7 轮重放混合末段 | [与存档比较](compare.txt) |
| 例外角度与平移 | 51、102 阶字符枚举，两个有限域各算 1,596 组，特征零检查点、切向与张成 | [字符](characters.txt) · [第一组秩](rank.txt) · [第二组秩](rank2.txt) |
| 旋转伙伴 | 对十七边形全部 2,535 个区间另算状态与投影 | [环状态与观测数](rotation.txt) |
| 三阶分组 | 重建并另验全部 16 棵树的每个叶子 | [读树记录](h3.txt) |
| 等差角 | 从头计算 1,952 带，另验 10 带的完整树 | [逐带结果](ap.txt) · [分阶统计](ap-summary.txt) · [读树记录](trees.txt) |
| 六阶实位移 | 核账 192 带，其中两种定向各 16 带重算并另验完整树 | [核账与等差角比较](coverage.txt) · [32 带读树记录](offset.txt) |
| 非等差角域 | 所有留存角域的父域、维数、空隙上界、闭方向区间，含对照网格 | [逐级核对](cells.txt) |
| 混合型 | 第 0 轮全部，第 1 至 7 轮按分组和维数抽查，另核全部第 7 轮余项 | [逐级抽查](mixed.txt) · [抽样输入](examples.txt) · [末段](last.txt) · [局部方程](local_smt.txt) |

### 按原算法重放并比较

以下 `python3` 应能导入共同脚本所需的库。`D` 为新建工作目录，保留它可继续下方的比较。不得用 `-O` 关闭 Python 断言。

~~~sh
set -e
D=$(mktemp -d)
R=five/seventeen/review
for part in python fixed direct
do
    python3 -B five/replay17.py --part "$part" --out "$D/run-$part" --jobs 6
done
python3 -B five/seventeen/audit.py --grid > "$D/grid.txt"
python3 -B five/seventeen/check_reduction.py 复核记录/十七边形/mixed/stage7.txt \
    --jobs 4 --tail "$D/tail7.txt" > "$D/verified7.txt"
python3 -B "$R/compare.py" "$D"
~~~

[比较脚本](../../../five/seventeen/review/compare.py)对代数、保向、旋转伙伴结果、混合尾表与日志作字节比较。三阶分组标准输出剔除耗时再比。编译进度、临时文件路径和诊断进度不计入数学结果。

### 分别复算各项独立检查

~~~sh
python3 -B "$R/characters.py"
python3 -B "$R/rank.py"
python3 -B "$R/rank.py" --second
python3 -B "$R/rotation.py"
python3 -B "$R/h3.py" --jobs 2
python3 -B "$R/progressions.py" "$D/ap-review" --jobs 5
python3 -B "$R/coverage.py" --fresh "$D/ap-review/ap.txt"
python3 -B "$R/ap_trees.py" --jobs 2
python3 -B "$R/offset.py" --jobs 2
python3 -B "$R/cells.py"
python3 -B "$R/local_smt.py"
~~~

[检验源码](../../../five/seventeen/review/)沿用并改写[十三边形的独立实现](../../../five/thirteen/review/)和[共用读树及观察程序](../../../five/review/)。搜索程序在临时目录导出二分方向、观测点与证书索引，另一程序按整盒的严格界判断。导出的临时树在本次验完后释放。没有改写原始搜索源码或覆盖原日志。

`progressions.py` 的普通 1,949 带使用原检验器，三个指定带仅在临时副本扩大方向判据的适用范围。普通带采用 `-O3 -ffp-contract=off`，三个指定带和另行读树的检验器还启用未定义行为检测。`offset.py` 的 32 带为确定性抽样，选取时考虑了定向、带号和复算成本，无随机抽样的统计含义。`--all` 可改为全部 192 带，耗时显著增加。

### 逐轮观察混合型检验

~~~sh
python3 -B "$R/mixed.py" --jobs 4 --restart --inputs "$D/examples.txt"
python3 -B "$R/last.py" --jobs 4 --restart
~~~

`mixed.py` 对第 0 轮的 56 个分组全部重算。后七轮按 $J$、维数、奇偶性及有无保留子域分层选取 113 个输入，分别单独运行，复查输出的全部子域。`examples.txt` 首四列依次为轮次、$J,d$ 及顶点集合编号。`retained` 是该批抽样输出的条数。`failed` 是被独立精确覆盖检验再次驳回的零一方程数，`empty` 和 `ranges` 分别是核验的半空间不可行证书与区间界数。原程序的浮点试探点只决定尝试顺序。

`last.py` 先对第 7 轮及对照网格第 9 轮按有理数重新分组。标为 `geometric` 的记录全部用半径 5 重算，再检查输出恰为[原尾表](../mixed/tail7.txt)中从 1 开始计数的第 49、50、51、52、55、56 行。余项逐级传递，最后一层仍有任何输出都会失败。其余各类使用 `local_smt.py` 中的整域检验。后者另有两项可满足的对照。

两项观察程序均在临时副本中接入三种检查。角域用有理凸包和切线比较，位移多面体用整数线性组合，局部赋值用反建的行列关联。`--restart` 在第一轮精确覆盖搜索未决时使用 [restart.hpp](../../../five/seventeen/review/restart.hpp)，从初始约束重建每一步的可选列。几何查询原本按需检查列，未检查的列保持可选。重启时只用占用冲突及空行传播估计选行顺序，实际选列仍逐一应用全部已知禁用条件。早期试验在部分稀疏约束上耗时过长，已停止重复批次，归档只采用重新完整运行的输出。达到搜索预算、终止或超时均不计为矛盾。
