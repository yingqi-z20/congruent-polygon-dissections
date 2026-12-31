# 正二十三边形全等五分的复核记录

[研究索引](../../five/prime/README.md) · [旋转伙伴](../旋转伙伴/README.md) · [保向非等差](../素数边/README.md)

[正二十三边形的反证初稿](../../five/二十三边形.md)收拢各分支。混合非等差和六阶实位移均已有零未决的记录。记录检查、单轮复算及全程重新计算的范围分别列出。仍待独立审查。

## 三阶分组

[说明](../../five/prime/三阶分组.md) · [初验](三阶初验.txt) · [全带复算](三阶格点.txt) · [进度](三阶格点.log)

初验的末段使用格点试探。再次用 GCC 和未定义行为检查重算十六段，全程启用格点试探，得到 116,371,963 个叶盒、193,365 张清单。格点只服务于候选搜索，最后由原布尔树及整数半平面判定。[一只小盒](格点样例.txt)另有 Python 实现核对 82 个观测的[结果](样例核验.log)。

~~~sh
python3 -B five/prime/check_third.py
python3 -B five/prime/third.py 23 --lattice --jobs 8 --out tmp/third-replay23
~~~

输出包含运行时间，比较时应去掉时间。两个版本的清单缓存不同，计数可以不同。

## 等差角

[说明](../../five/prime/ap/README.md) · [分段记录](等差角.txt) · [汇总](等差角汇总.txt) · [进度](等差角.log)

用 GCC 和未定义行为检查重算了全部 3,648 段。每段单独启动程序，必须正常退出、输出非空且无错误输出。复算时已比对远端使用的两个源文件和生成的头文件。此后程序只对 $p\ge29$ 增加进一步细分和种子试探，23 边形的检验条件保持原样。在本地重新计算角带集合及各列求和，与远端输出的汇总逐字节一致。总计 961,643,137 个叶盒，59,431,928 次清单生成或顶点判据成功。

~~~sh
python3 -B oddsmall/prime_ap_log.py 复核记录/二十三边形/等差角.txt 23 > /tmp/ap23.txt &&
  cmp /tmp/ap23.txt 复核记录/二十三边形/等差角汇总.txt
python3 -B five/prime/ap/run.py 23 --out tmp/ap23-replay --jobs 9
~~~

第一条检查记录完整性。第二条重新计算全部角带，两个输出目录均应选用新路径。

另在 Mac 上用 Clang 和未定义行为检查，重新编译并计算[七段样本](等差角抽查.txt)。它们包括叶盒数最多的一段、最后完成的一段以及启用额外判据的五段。各行记录都与 GCC 结果逐字节相同。只抽查了这七段。

~~~sh
python3 -B five/prime/ap/run.py 23 --out tmp/ap23-sample --build &&
while read h s b k
do
  tmp/ap23-sample/checker "$h" "$s" "$b" "$k" || exit 1
done > /tmp/ap23-sample.txt <<'BANDS'
15 1 0 13
18 1 1 1
27 7 0 8
30 1 1 9
36 13 1 1
54 5 1 0
66 23 1 9
BANDS
cmp /tmp/ap23-sample.txt 复核记录/二十三边形/等差角抽查.txt
~~~

## 混合非等差角

[几何和算法](../../five/twentythree/README.md) · [阶段连续性检查](../../five/twentythree/audit.py) · [输出](阶段核对.txt)

| 阶段 | 入口和记录 | 输入行 | 保留行 | 保留方向段 |
|---:|---|---:|---:|---:|
| 0 | [初始覆盖](mixed/summary.txt) | 0 | 209,154 | 209,154 |
| 1 | 同上 | 209,154 | 27,266 | 61,713 |
| 2 | 展开顶点集 | 295,981 | 46,540 | 99,260 |
| 3 | 同上 | 46,540 | 38,861 | 68,165 |
| 4 | 同上 | 38,861 | 48,705 | 91,302 |
| 5 | [端点下界](endpoints/summary.txt) | 48,705 | 42,912 | 55,497 |
| 6 | [共用反射轴](axis/summary.txt) | 42,912 | 10,916 | 18,696 |
| 7 | [深层检验](deep/summary.txt) | 10,916 | 6,397 | 11,312 |
| 8 | [单侧和共轴](strong/summary.txt) | 6,397 | 6,019 | 17,659 |
| 9 | [非零组边界点](edge/summary.txt) | 6,019 | 5,813 | 17,448 |
| 10 | [全部组边界点](reach/summary.txt) | 5,813 | 1,170 | 2,444 |
| 11 | [加密取点](fine/summary.txt) | 1,170 | 669 | 1,140 |
| 12 | [十六等分点](narrow/summary.txt) | 669 | 1,366 | 2,601 |
| 13 | [角标权重](priced/summary.txt) | 1,366 | 1,327 | 1,467 |
| 14 | [半周差切分](sheared/summary.txt) | 1,327 | 874 | 1,008 |
| 15 | [积分权重](integrated/summary.txt) | 874 | 300 | 402 |
| 16 | [两次归一化](finale/summary.txt) | 300 | 0 | 0 |

不同阶段允许把一个角域分成多个子域，每个子域单独存方向段，计数不保证单调。第九阶段的 $J=0$ 记录有 5,248 行、16,847 段，从第八阶段原样转入。

[单侧法向检验](../../five/prime/mixed/单侧法向.md)单独作用于第七轮原方向段时，直接排除其中 3,600 段。用[分数计算](../../five/twentythree/check_sides.py)核对了[按组计数](单侧核验.txt)。这一数字与后续阶段排除的段数可能重叠。

从项目根目录运行。各生成目录均需使用新路径。停止于非空阶段时，核验器先写出完整的清单和汇总，再抛出 unresolved regions in last stage 表明仍有未决域。按阶段分别启动下一条命令，不要将此前异常视为证明完成。仅重算后期时可以使用相应存档的 stageN.txt。各阶段的汇总和清单均保留摘要。最初作业在第四轮后切换策略，第一份日志保留至该轮的最后一行。

~~~sh
python3 -B five/twentythree/constants.py
python3 -B five/twentythree/derive.py tmp/source23
python3 -B tmp/source23/p23/replay.py --out tmp/base23 --last 4 --fast --jobs 33
python3 -B five/twentythree/advance.py tmp/source23 --resume tmp/base23/stage4.txt --out tmp/ep23 --last 5 --jobs 16
python3 -B five/twentythree/advance.py tmp/source23 --resume tmp/ep23/stage5.txt --out tmp/axis23 --last 6 --fast --jobs 39
python3 -B five/twentythree/advance.py tmp/source23 --resume tmp/axis23/stage6.txt --out tmp/deep23 --last 7 --fast --jobs 39
python3 -B five/twentythree/advance.py tmp/source23 --resume tmp/deep23/stage7.txt --out tmp/strong23 --last 8 --fast --jobs 39
python3 -B five/twentythree/advance.py tmp/source23 --resume tmp/strong23/stage8.txt --out tmp/edge23 --last 9 --fast --jobs 27
python3 -B five/twentythree/advance.py tmp/source23 --resume tmp/edge23/stage9.txt --out tmp/reach23 --last 10 --fast --jobs 43
python3 -B five/twentythree/advance.py tmp/source23 --resume tmp/reach23/stage10.txt --out tmp/fine23 --last 11 --fast --jobs 40
python3 -B five/twentythree/audit.py --fresh tmp/ep23
python3 -B five/twentythree/check_sides.py
~~~

[端点检验](endpoints/运行.log)在服务器上用 GCC 和未定义行为检查完成，本机用 Clang 和未定义行为检查[重新计算](endpoints/本机复算.log)，分组、清单、汇总逐字节一致。带 --fast 的其他阶段没有启用未定义行为检查。阶段连续性检查包括重新枚举顶点、前一阶段摘要和每组输入数量，不能代替几何搜索。

## 第十二阶段的交接与后续复算

[第十二阶段日志](narrow/运行.log)和[清单](narrow/stage12.txt)已收齐，顶点集、输入和输出摘要及各组计数均已核对。本轮细分使记录条数增加，逐行把方向段宽度相加，由 $20{,}102{,}394/2^{20}$ 步降至 $5{,}052{,}576/2^{20}$ 步。该指标会重复计算不同角域里的相同方向，不能解释为几何体积。可直接从第 11 阶段重算。

~~~sh
python3 -B five/twentythree/advance.py tmp/source23 \
  --resume 复核记录/二十三边形/fine/stage11.txt \
  --out tmp/narrow23 --last 12 --fast --jobs 22
~~~

日志中的末轮未决提示对应保留的 2,601 段。第十三阶段另加整数权重检验，仍以完整的清单与汇总为准。

[积分权重](积分权重.txt)和[补表](积分补表.txt)的整数程序输出见[原表检查](积分权重.log)、[补表检查](积分补表.log)。[末轮的 GCC 记录](finale/运行.log)和[Clang 记录](finale/本机复算.log)都启用了未定义行为检查。两次从同一个 stage15.txt 开始，对 19 个角盒作 37 次检验，合计 42,542 个五维域节点、220,834 次来源查询，域的顶点数最大为 114。单个来源超预算的 27,755 次按可能处理，最终各域都由已查明的矛盾排除。此后再检验未被角盒完整包含的部分和 $x\ge1/1024$ 的必要部分。对 300 条记录共处理 303 个角域，输出为空。

复核中曾发现早期五维程序按包含关系删去半空间的方向有误，已丢弃该版输出。最终的[五维程序](../../five/twentythree/tangent.cpp)只比较完全相同的项，超出全域的项用所有顶点检查。临界半径采用 $1/8$。两次的权重检查、全部五维计数、分组文件、顶点文件、输入摘要、方向清单及汇总均按字节相同，运行耗时不比较。跨编译器复算不能独立验证几何推导。

~~~sh
python3 -B five/twentythree/advance.py tmp/source23 \
  --resume 复核记录/二十三边形/narrow/stage12.txt \
  --out tmp/last23 --last 16 --jobs 12
python3 -B five/twentythree/audit.py --fresh tmp/last23
~~~

### 从初始角域重新计算混合分支

[运行日志](replay/full.log) · [各轮汇总](replay/summary.txt) · [与分轮存档比较](replay/audit23.txt)

已在服务器上用 GCC、标准库断言及未定义行为检查重新完成第 0 至 16 轮。没有使用中间方向清单作为起点。运行日志末轮累计 28,485.73 秒。取回的 48 个源文件及输入文件与本地文件相同，15 个派生程序文件也与本地重新生成的版本逐字节相同。按进程的完成顺序分三批取回第 0 至 7 轮、8 至 12 轮和 13 至 16 轮的分组与方向清单，合并后用最后一份总表作检查。

~~~sh
python3 -B five/twentythree/derive.py tmp/new-source23
python3 -B five/twentythree/advance.py tmp/new-source23 \
  --out tmp/new-run23 --jobs 36
python3 -B five/twentythree/audit.py --fresh tmp/new-run23
~~~

全部 17 轮的分组、方向清单、顶点清单及各轮汇总行与分轮存档逐字节相同，末轮剩余零段。另核对日志前 40 行的权重与五维检查结果相同。复算沿用同一几何算法，独立审查仍需检查算法和统一归约。

## 六阶实位移

[证明](../../five/offset/证明.md) · [内点方法](../../five/offset/内点清单.md) · [完整分段](六阶实位移.txt) · [汇总](六阶汇总.txt) · [预存清单](内点清单.txt) · [布尔重检](内点核验.txt)

| 定向 | 初始尺度的段 | 细分段 | 其中用预存树 | 叶盒 | 未决 |
|---:|---:|---:|---:|---:|---:|
| 0 | 255 | 16 | 0 | 230,175,904 | 0 |
| 1 | 510 | 16 | 2 | 1,016,732,200 | 0 |

预存树只用于最后两个难段。原始计算中这两段在本机用 Clang 和未定义行为检查完成，进度输出的间隔为十万个叶盒。存档的程序间隔为五十万，检验规则相同。其余段从各段的完成记录合并。下列前两行核对分段的有理端点及树的局部方程。最后两行分别重新计算两个难段、全部 797 段，选择新目录。完整重算的处理器耗时较长。浮点选树可能导致计数有差别。

~~~sh
python3 -B five/prime/offset_table.py 23
python3 -B five/offset/check_bank.py 23 复核记录/二十三边形/内点清单.txt
python3 -B five/prime/offset_table.py 23 --replay tmp/of23focus --only focus --jobs 2
python3 -B five/prime/offset_table.py 23 --replay tmp/of23all --jobs 12
~~~

用存档入口单独[再算两个难段](六阶难段复算.txt)，Clang 启用未定义行为检查。各段的叶盒数为 316,233 和 318,327。除处理器时间外，包括树的详细计数在内的输出与原记录一致。

### 关闭预存树的另一条复算路径

服务器上另用 GCC、标准库断言和未定义行为检查，把两种定向的 $[185/256,186/256]$ 都从头计算。共[32 段](六阶细分复算.txt)，[运行记录](六阶细分复算.log)。直接设置尺度分母 240000，关闭所有预存树。原来两个难段有 284,652 和 386,895 个叶盒，均无未决。与当前源码按默认宏预处理的内容相比，忽略空行后相同。

将原表的 32 段整体替换后，[另一份汇总](六阶替代汇总.txt)仍无空隙和未决，共 1,246,945,091 个叶盒。其余 765 段与原表共用，不能算作两次独立全程计算。

~~~sh
python3 -B five/prime/offset_table.py 23 --no-bank23
python3 -B five/prime/subsets.py offset23 --out tmp/of23-extra --jobs 8
~~~
