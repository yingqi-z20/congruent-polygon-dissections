# 正十一边形五等分复核记录

[定理 40](../../five/十一边形.md)讨论有限个有内部闭多边形的并，允许反射和不连通。以下记录的是计算机辅助证明稿的复算情况。数学归约、必要条件、枚举的完备性与误差估计须另行审查。独立复核某个局部证书不会自动验证全篇。

## 复核结论

在本次复核范围内，校订后没有发现仍会改变结论的缺口。需要特别记录下列几处。原先十组的计算结果保留，原因可逐项核对。

| 正文位置 | 发现与处理 | 对结论的影响 |
|---|---|---|
| 正中心顶点分组 | $p_5,p_6$ 相邻。原稿误写为 $X$ 只能接触其中一个。应为至少一个，允许两个都接触。 | [直接枚举](顶点子集.txt)的 47 个集合中有 13 个两点都含，原程序已包含。最后两组由跨度另推恰有一个。 |
| 正中心投影误差 | 同时计入源、目标的位移系数。常量、函数值、导数和整数除法均重新估计。 | [推导](../../five/review/严谨复核.md)给出的合计误差小于原来留出的余量。 |
| 反射归约、短弧 | 明确三阶分组所用的定向假设。补出负中心旋转恰到镜像顶点的处理，并区分局部接触与覆盖整块切角。 | 对应原有分支，不再靠略述推断前提。 |
| 两平台输出 | 固定三阶试点的随机取数顺序。负中心的乘加收缩与等差角、六阶实位移的镜像同值比较分别核对。 | 保留原始差异和复核依据。 |

此处的“另写检查器”是同一研究过程中采用不同算法交叉验证。整份手稿仍待外部独立评阅。

## 复算范围

从项目根目录运行。每次用新的输出目录，保留断言。默认编译参数包括 C++17、<code>-O3 -ffp-contract=off -D_GLIBCXX_ASSERTIONS -fsanitize=undefined -fno-sanitize-recover=all</code>。除 <code>--part python</code> 和可选的证书生成器外，Python 使用标准库即可。[依赖版本](../../oddsmall/requirements.txt)含完整数学环境。

~~~sh
python3 -B five/replay11.py --part python --jobs 2 --out /tmp/n11-python
python3 -B five/replay11.py --part cpp --jobs 4 --out /tmp/n11-cpp
python3 -B five/replay11.py --part positive --jobs 2 --out /tmp/n11-positive
~~~

去掉 <code>--part</code> 可顺次运行三组。并发数只影响调度。没有使用 <code>--fast</code> 跳过未定义行为检测。前置计算的结果分别在 [python](python/) 与 [cpp](cpp/) 下，正中心继续使用[前篇域表](../../five/mixed/logs/)及[逐行汇总](../../five/positive/logs/)。

| 步骤 | 范围及核验结果 |
|---|---|
| [Python](python/python.txt) | 10 项。包括两个代数分支、反射小阶例外、张成与有向图、保向角、短弧对偶、三连表、$R=1$ 字符分类和六阶混合组等恒等式。字符分类用 [seven/characters.py](../../seven/characters.py) 的 $R=1$ 输出与[直接推导](../../five/旋转伙伴.md)比对。 |
| [旋转伙伴](cpp/rot.txt) | 含 11 的六个边数共 212 组、18,576 个连续区间、235,527,686 个结点。 |
| [三阶分组](h3顺序.txt) | 固定试点次序后，16 个角带共 1,723,552 个末端盒。已另用[整棵分割树](../../five/review/h3tree.txt)和[独立核验器](../../five/review/h3.cpp)逐盒重算，见[详细记录](三阶逐盒.txt)。另对 [14,348,907 组局部输入](compare.txt)核对了快速预测和逐项计算。 |
| [六阶实位移](cpp/offset.txt) | 两种定向各 64 个角带，共 59,462,544 个末端盒，均无余域。 |
| [等差角](cpp/ap_count.txt) | 48 种阶数、步长、定向的组合各 16 带，共 48,643,091 盒、303,415 张清单。 |
| [短弧](cpp/chord.txt)和[负中心](cpp/negative.txt) | 短弧共 10 组。负中心 24 个移位系统及 12 种模式均通过。 |
| [正中心](../../five/positive/证明.md) | 从有理开三角形开始。十个顶点组中有八组直接结束，另两组输出 960 和 588 条记录。之后 1,548 条输入全部排除，见[汇总](../../five/positive/logs/summary.txt)。 |

## 不同机器上的检查

* Apple Silicon，Apple clang 21.0.0，Python 3.12.16 和锁定的五项依赖。从主包解压的目录顺次完成[全链重算](本机全链.txt)。Python 组 10 项正常结束，11 份输出文件与存档逐字节相同。C++ 前置组 924 项的 8 份输出文件去掉处理器时间后与 Linux 的地址检查版相同。正中心从十组起点开始及从已重建的两份存档开始分别运行。加入下述第二份证书后，再次重算末两组，逐行表保持一致。
* Linux x86-64，GCC 13.3.0，Python 3.12.3。调度使用空闲优先级。前置的 C++ 组 924 个任务全部正常结束。正中心十组从头重建，连同末两组和整数角检验一次运行完毕。
* [本机十组汇总](clang.txt)与[另一平台十组汇总](gcc.txt)除处理器时间外逐行相同。两份中间域表中所有 <code>open</code> 行与原存档相同。两台机器的[逐行表](../../five/positive/logs/trace.tsv)、[整数角记录](../../five/positive/logs/integer.txt)、[最终汇总](../../five/positive/logs/summary.txt)逐字节相同，故只保存一份。
* 三阶检验第一次在 GCC 上得到 [1,730,902 个末端盒](cpp/h3.txt)。原程序在一次函数调用的两个参数中分别取伪随机数，编译器可选择参数求值次序。调换取数次序后在本机完整复现了该计数。现改为先取半径、后取角度。[本机](h3本机.txt)与 [GCC 重算](h3顺序.txt)都与[旧稿](../../five/h3/logs/11.txt)相符，比较时忽略处理器时间。试点用于寻找清单，每张清单还须对整个盒子作整数检查。
* 负中心旧日志和本次重算的线性规划次数有差异。例如首个模式原为 94,431 次，新为 93,427 次。本机分别启用和禁用浮点乘加收缩，完整复现了两种输出。[本机关闭收缩的结果](negative本机.txt)与 [GCC](cpp/negative.txt)相符。线性规划只提议分支或非负乘数，正式判空由整数核验负责。
* Linux x86-64 的 Clang 18.1.3 还从专包提取的程序和输入重跑了[前置 924 项](提取复算前置.txt)与[正中心十组](提取复算正中心.txt)。[逐项汇总](linux-clang/)与固定试点次序后的 GCC 地址检查输出在去掉处理器时间后一致，正中心三份结果文件与存档逐字节相同。
* 增加地址检查后，Linux 重新完成[前置 924 项](前置地址检查.txt)，逐项汇总在 [asan](asan/) 中。本机从头完成[正中心十组](正中心地址检查.txt)，包括 1,548 条续算。分别在上述后两条命令中增加 <code>--asan</code>，同时换用新输出目录即可重放。未报告地址错误或未定义行为。这类检查无法证明数学推导或所有可能程序路径正确。

## 从短到长的复核办法

[逐项复核](../../five/review/严谨复核.md)列出两处重要的文稿校订、分支先后、边界和等号。[代数复核](../../five/review/代数复核.md)说明角度穷举与矩阵秩，[计算复核](../../five/review/计算复核.md)解释下面各项检查的作用。运行目录均为项目根目录。

~~~sh
python3 -I -S -B five/review/replay.py --quick
python3 -I -S -B five/review/replay.py
python3 -I -S -B five/review/replay.py --cpp
python3 -I -S -B five/review/negative_trace.py
python3 -B five/positive/replay.py --only-tail --jobs 2 --out /tmp/n11-tail
~~~

1. 第一条仅用标准库，包含[存档检查](../../five/audit.py)、[舍入界](舍入界.txt)、[旋转伙伴的 1,122 个区间](旋转区间.txt)、三份归一化证书、33 个错误样本、两平台的前置检查比对、[分割树计数](树形计数.txt)以及裁剪、角域、边界来源和局部赋值四项统计的内部核对。还以有理数检查[中间域](续算域.tsv)的维数、顶点次序及与父域的包含关系。此步骤读取已保存的负中心输入表和逐带统计，不重新生成它们。
2. 第二条另核对[保向非等差的平面裁剪](平面复算.txt)，在 27,055 个结点上[逐项比较](平面逐点比对.txt)占用、待补和原三维参数域的顶点。还重建[角度分类](角度分类.txt)，用两个有限域分别核验[逐块秩](逐块秩.txt)和[逐块秩副本](逐块秩副本.txt)。前两条无须安装数值库。
3. 第三条追加八次 C++ 编译及测试。含[顶点子集](顶点子集.txt)、[离散比对](离散比对.txt)、[三阶逐盒复查](三阶逐盒.txt)及三阶、等差角、六阶三种树形记录的 39 个错误样本，编译器需支持地址与未定义行为检查。[本机记录](附加检查.txt)与 [GCC 记录](附加检查GCC.txt)逐字节相同。三阶分割树可另用 <code>python3 -I -S -B five/review/h3_trace.py</code> 自原程序重新导出并作逐字节比较。
4. 第四条重新编译并执行负中心程序，核对全部 [256 条归一化输入](负中心用例.txt)。它和第一条联合使用时，无须单独信任已保存的输入表。在两个平台均成功复现。
5. 第五条读取两份存档角域表，重算末段全部记录。只有全链中的正中心重算才会从初始角域重建这些存档。

### 单域重算

~~~sh
python3 -I -S -B five/review/transfer.py --replay --jobs 2
~~~

这项[重算](../../five/review/transfer.py)为每一个域都启动新的进程。五顶点细分转交 92 个域，四顶点第二轮另有 12 个域。核对这 [104 个域](续算域.tsv)的来源、几何参数及两轮的连续交接，再按原行核对统计，详见[结果](续算核对.txt)与[说明](../../five/review/计算复核.md)第十一节。加 <code>--asan</code> 启用地址检查。两个平台各自完成 1,652 次单域调用，输出的中间表和汇总均逐字节相同。

### 边界点与局部枚举

~~~sh
python3 -I -S -B five/review/boundary_trace.py --jobs 2
python3 -I -S -B five/review/boundary_trace.py --faults --asan
python3 -I -S -B five/review/paired_trace.py --part test --asan
python3 -I -S -B five/review/paired_trace.py --part negative --asan
python3 -I -S -B five/review/paired_trace.py --part base --jobs 2
python3 -I -S -B five/review/paired_trace.py --part tail --jobs 2
~~~

* [边界复核](../../five/review/boundary_trace.py)按上节的中间域表逐域调用末两组程序，复查了[所有 8,236,480 次失败的来源询问](边界来源.txt)，并检出[八个特意引入的错误](边界错例.txt)。只作小规模试跑可用 <code>--sample</code>。
* [另一套局部枚举](../../five/review/paired_trace.py)的第一步把[小图结果](局部对照.txt)和直接列举的选列子集比对。后面三步分别检查[负中心](负中心局部.txt)、[正中心十组](正中心初筛局部.txt)、[正中心续算](正中心续算局部.txt)用到的禁列以及由这些禁列得到的局部判空。合并运行可将后三条改为一条，省略 <code>--part</code> 即可。
* 这两项复核使用临时插入的观察代码。前一项另核对来源和禁列的几何理由。后一项把传入的禁列视为给定条件，另核对二值赋值和联合限制的推理。两项的计数单位不同，详见[计算复核](../../five/review/计算复核.md)第十二、十三节。

### 怎样抽查指定的一行

行号从 1 开始，按原始域表分别编号。下列命令选取三个处理方式不同的例子。第一条只需标准库，第二条从这三行开始重算，第三条用上面的边界核验器检查相应的末段输入。第三条依赖中间域表，若要验证这些域来自原输入，先运行第二条。

~~~sh
python3 -I -S -B five/review/transfer.py --row 13 13
python3 -I -S -B five/review/transfer.py --replay --asan \
  --row 04 180 --row 04 182 --row 13 13 --jobs 2
python3 -I -S -B five/review/boundary_trace.py --asan \
  --row 04 180 --row 04 182 --row 13 13 --jobs 2
~~~

* [五顶点原表](../../five/mixed/logs/04.txt)第 180 行在细分步骤已经排除，没有进入边界检验。第 182 行在同一步分出 15 个输入，之后全部排除。
* [四顶点原表](../../five/mixed/logs/13.txt)第 13 行是单点 $(a,b)=(13/12,79/12)$。由 $h=132,\ A=13,\ B=79$ 可复原这两个角。原有三个闭方向区间。第一轮留下的两条记录仍是同一个角位置，分别对应第 0、1 种顶点次序。第二轮后均为空。该行共有 45 次中途超过预算，均按尚可能处理。

[选行输出](选行复算.txt)中的 <code>scan_input</code> 是首轮输入数，<code>retry</code> 是交给第二轮的记录数，<code>open</code> 是末轮未排除数。[选行边界记录](选行边界.txt)中的询问数为 $26\,426+51\,280+8\,033=85\,739$，与两份原表所对应的[逐行表](../../five/positive/logs/trace.tsv)相符。这三个例子只演示阅读方法。

## 逐盒证书与平移、角度复查

三阶分割树已在主包内。另附的 <code>正十一边形五等分-分割树.zip</code> 保存等差角和六阶两套原始整数清单及二分树。只想核对计数可运行以下第一条。其余两条假定在项目根目录，若主包和树包分别下载，请将示例路径换成树包所在位置。无需自行解压树包。

~~~sh
python3 -I -S -B five/review/trees.py
python3 -I -S -B five/review/trees.py \
  --verify output/正十一边形五等分-分割树.zip
python3 -I -S -B five/review/trees.py --jobs 2 \
  --replay output/正十一边形五等分-分割树.zip
~~~

[脚本](../../five/review/trees.py)的第二种调用检查树文件和镜像差异，第三种再编译两个独立核验器并逐盒验证。后者不用原浮点搜索程序。原始树中的[等差角差异](trees/mirror.tsv)和[六阶差异](trees/offset-mirror.tsv)全部为精确的镜像同值。第三条加 <code>--linux</code> 可复原并逐盒验证 Linux 生成的另一份数据，操作系统不限。已按此法在 Apple Silicon 上重建并检验全部 176 棵 Linux 树，另加 <code>--asan --jobs 2</code>，见[重建记录](重建分割树.txt)。也可不取树包，改用以下前两条命令，一边重做原搜索一边核验完整分割树。

~~~sh
python3 -I -S -B five/review/ap_trace.py --jobs 2 --out /tmp/n11-ap
python3 -I -S -B five/review/offset_trace.py --jobs 2 --out /tmp/n11-six
python3 -I -S -B five/review/dual_poly.py --jobs 2
python3 -I -S -B five/review/angles_trace.py --jobs 2
~~~

* [等差角的逐带结果](trees/ap.tsv)含 768 个角带。[六阶的逐带结果](trees/offset.tsv)另含 128 个角带。列名和不等式的意义见[计算复核第七、八节](../../five/review/计算复核.md)。两个导出程序可加 <code>--keep</code> 留存树文件。
* [三维裁剪观察](../../five/review/dual_poly.py)对[短弧](短弧判空.txt)和[正中心](正中心判空.txt)的判空重建非负整数乘数，正中心还检查每次查询的上下界。两张表分别用 <code>--part chord</code> 与 <code>--part positive</code> 生成。
* [角域观察](../../five/review/angles_trace.py)从有理凸包重验[正中心](正中心角域.txt)和[负中心](负中心角域.txt)的裁剪、降维和整组角度关系，并逐次检查负中心的线性矛盾。两张表分别用 <code>--part positive</code> 与 <code>--part negative</code> 生成。
* 后两条命令会从头重算相关分支，默认带未定义行为检查。可用 <code>--part</code> 分开检查，参数详见各自的 <code>--help</code>。在临时目录生成插入观察语句的版本，原文件不变。这四张统计表在两台机器上均逐字节相同。

## 三份归一化证书与局部形式化范围

~~~sh
python3 -I -S -B five/positive/check_near.py
python3 -I -S -B five/positive/check_near.py --uniform
python3 -I -S -B five/review/check_negative.py
~~~

* [原表](../../five/positive/logs/near.proof)共 11 个邻域，[132 个面与 413 个叶](near.txt)。
* [扩大表](../../five/positive/logs/uniform.proof)包含原表并放宽部分条件，共 44 个邻域，[528 个面与 6,420 个叶](统一邻域.txt)。
* [负中心](../../five/review/negative.proof)由 252 个整数角系统及 24 个半周移位系统组成，共 [3,312 个面与 3,457 个叶](负中心逐面.txt)。

生成器用数值线性规划提议乘数，核验仅用整数和有理数。检查存档证书无需再运行生成器。如需重建证书，请先安装数学依赖，换用新的目标文件。下列命令也会核验新文件。

~~~sh
python3 -B five/positive/make_near.py /tmp/new-near.proof
python3 -B five/positive/make_near.py --uniform /tmp/new-uniform.proof
python3 -B five/review/make_negative.py /tmp/new-negative.proof
~~~

可选的[局部 Lean 复核](../../five/positive/formal/README.md)使用 Lean 4.37.1 的标准库，核对正中心的整数轨道递推和相应禁区。九条公理查询的[本次输出](Lean.txt)只出现通常使用的三个公理。几何前提、共同归约和完整有限检验未在这个文件中形式化。
