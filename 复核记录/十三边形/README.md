# 正十三边形五等分的复算记录

**命题和范围。** [定理 41](../../five/十三边形.md)主张正十三边形不能分成五份全等的有限多边形并，允许整体反射、孔洞和不连通。共同归约、计算前提和[交叉核验](../../five/thirteen/复核说明.md)均为审阅内容。下列结论只针对该模型。全部程序都在本地文件上运行，无需访问计算服务器或联网服务。

## 环境和最短重放路径

原代数程序用 Python 3.12.16，python-flint 0.9.0、SymPy 1.14.0 和 mpmath 1.3.0。C++ 主运算使用 x86-64 Linux、Python 3.12.3、GCC 13.3.0，观察程序使用 Clang 18.1.3。另用 arm64 macOS 的 Apple Clang 21.0.0 复算混合型。正式几何运算开启未定义行为检测和禁止遇错后继续的选项。重放需 C++17 及有符号 128 位整数扩展。不要禁用 Python 的断言。

以下命令均从项目根目录执行，各输出目录必须为新名称。并行度可按本机资源调整。只核对已存记录时，运行第一行即可，无需第三方库。它检查逐带计数、顶点集合、逐轮输入和剩余域的摘要。后两行用于从头复算，安装依赖只需在新环境中做一次。

~~~sh
python3 -I -S -B five/thirteen/audit.py
python3 -m pip install -r five/thirteen/requirements.txt
python3 -B five/replay13.py --jobs 8 --out /tmp/p13-full
~~~

[重放程序](../../five/replay13.py)按下列四组依次执行。本次实际按组分别运行，源码和使用的参数表相同。只复核一组可追加 `--part` 和组名。

* `python`　[九份前置输出](python/summary.txt)包括旋转和反射八型、例外小表、张成与空隙、保向非等差角等。保向非等差角的[五组重放](python/verify_direct13.txt)都没有可完成的赋值。
* `fixed`　以原区间表核对[旋转伙伴](fixed/raw/rot.txt)，表中含六个边数。另核对正十三边形的[三阶 16 带](fixed/h3.txt)和六阶两种定向各 64 带，分别见[保向](fixed/offset0.txt)和[反向](fixed/offset1.txt)。每一带从完整参数盒开始。六阶的双清单排除已经计入叶数。[全部 145 个任务](fixed.log)正常结束，见[汇总](fixed/summary.txt)。
* `ap`　按 $h=9,12,\ldots,36$、允许的定向及全部本原步长生成任务，恰有 70 组、1,120 带。见[每带原始记录](../../five/thirteen/logs/ap.txt)和[按阶数统计](../../five/thirteen/logs/ap_count.txt)。两个特别角带调用补充方向判据，其余 1,118 带沿用普通检查器。
* `mixed`　从全部分组及完整开三角形开始。先核对[188 个顶点集合](mixed/forms.txt)和[292 个比值矩形](mixed/tilt.txt)，再按[八轮汇总](mixed/summary.txt)重做连续角度和位移排除，见[原始运行输出](mixed.log)。`stage0.txt` 至 `stage7.txt` 保存每轮全部未决记录，最后一份按设计为空。对应的 `group` 文件给出分组计数。

## 区间检验的读法

| 分支 | 正十三边形的范围 | 末端盒 |
|---|---:|---:|
| 三阶分组 | 16 带 | 2,252,087 |
| 六阶实位移，第三份保向 | 64 带 | 20,609,308 |
| 六阶实位移，第三份反向 | 64 带 | 128,922,141 |
| 等差角，两种定向 | 1,120 带 | 259,760,564 |

上述 1,264 带共 411,544,100 个末端盒。三组分割树另行生成并逐叶核验，分支计数与本次主运行逐带一致。三阶的[摘要](trees/h3/summary.txt)中，394 个盒由重心排除，2,251,693 个由观测清单排除。六阶的[逐带表](trees/offset/bands.tsv)中含 46,919,096 个由成对检查排除的盒。等差角的[逐带表](trees/ap/bands.tsv)中，方向检验排除了 49,781 个盒，内部再查 62,897 个方向小格。

在 Linux 上先[导出并核验](trees.log)，再[重新生成并打包](trees/export.log)。两次生成的 1,249 份原始记录逐份摘要一致，三阶的 16 带合用一份记录。在 macOS 上从压缩包[读回重验](trees/darwin.log)，跳过搜索，逐叶重算。三类逐带结果、统计和文件摘要均与 Linux 一致。Linux 的两处编译警告涉及单行语句缩进。macOS 日志开头的提示只涉及进程优先级设置。各核验器均正常结束。

旋转伙伴另有 1,458 个闭区间。混合非等差型使用角度凸包与位移多面体，计数单位与上表不同。实际运行为 136,930 次角域访问、1,131,428 次方向区间检验、232,440,865 次边界根查询。中间有 624,854 次位移检验因预算上限而放行，后续细分或复查后未决为零。

轮次从 0 起算。第 0 轮留下 63 个孤立点、2,758 条线段和 14,404 个二维域。第 1 轮剩下的 2,788 条记录按适用的顶点集合展开，得到第 2 轮的 7,070 条输入。第 6 轮仍有 4 条线段和 31 个二维域。第 7 轮全部排除。可按各轮记录的第 5 列核对维数，详见[连续参数检验](../../five/thirteen/计算说明.md)第六节。

在 arm64 macOS 上另从初始域[完整运行一次](darwin.log)，未读取 Linux 的中间文件。两次运行的顶点表、比值矩形结果、八轮未决记录、八轮分组表和总表共 19 份文件，逐字节比较一致。这里只另存 macOS 的[总表](darwin.txt)，其中逐轮列出未决记录的 SHA-256。

## 短例与逐项检查

如需先看两处新增论证怎样落到程序上，可运行[短例](../../five/thirteen/review/sample.py)。它从头重算两条特殊等差角带，再检验 292 个比值矩形，并逐行读入第 6 轮留下的[35 条记录](mixed/stage6.txt)，单独执行第 7 轮。

~~~sh
python3 -I -S -B five/thirteen/review/sample.py --cxx clang++ --asan
~~~

本机打开地址和未定义行为检测后，两带分别有 62,609、246,225 个末端盒。每行末尾编号 10 的分子是方向检验成功的盒数。混合型的 35 条输入均属于 $(J,d)=(0,5)$，其中 16 条和 19 条分别对应互为镜像的两个顶点集合。共用 31 次方向区间检验、1,913 次边界根查询，预算放行和最终未决都是零，见[短例输出](extra/sample.txt)。这个短例不重新生成前七轮记录，也不覆盖另外 1,118 带。

## 附加复核

下列检查只用 Python 标准库。最后一项通过解释器的跟踪接口逐结点读取原有理裁剪程序，宜在单独进程运行。

~~~sh
python3 -I -S -B five/thirteen/review/characters.py
python3 -I -S -B five/thirteen/review/rank.py
python3 -I -S -B five/thirteen/review/rank.py --second
python3 -I -S -B five/thirteen/review/rotation.py
python3 -I -S -B five/thirteen/review/planar.py
python3 -I -S -B five/thirteen/review/compare.py
~~~

[附加记录](extra/)中的两次秩计算均通过 630 组。普通平面复算先换选行次序，逐点比对时才恢复原次序。不能把两次的搜索总数相加作为覆盖量。

[分割树检查](../../five/thirteen/review/trees.py)会重新运行三阶、等差角、六阶三种搜索，把每个角带的临时证据交给另一套 C++ 核验器。可用 `--part h3`、`--part ap`、`--part offset` 单独运行。`--keep` 可保留原流，之后用 `--read-dir` 指定前一次输出中的 `trees` 目录即可跳过搜索。

~~~sh
python3 -I -S -B five/thirteen/review/trees.py --out /tmp/p13-trees --jobs 8
python3 -I -S -B five/thirteen/review/mixed.py --out /tmp/p13-check --jobs 8
~~~

## 混合型的逐项核对

[混合型重放核对](../../five/thirteen/review/mixed.py)默认对本目录的 `mixed` 记录作逐轮对照。也可加 `--records /tmp/p13-full/mixed` 指向刚刚重算的目录。程序在临时副本中加入额外检验，从全部 30 个分组的完整角度域起算。各轮调整分批方式后，输出记录的多重集和五项运算计数均与主运行一致。见[日志](audit.log)、[逐轮表](audit/audit.tsv)及[八轮汇总](audit/summary.txt)。

| 核验内容 | 次数 | 逐项核对的方法 |
|---|---:|---|
| 角域裁剪 | 157,197 | 重建凸包，检查保留点与交点 |
| 舍弃线段 | 46,249 | 重算直线同余与三分之一周条件 |
| 舍弃单点 | 2,900 | 重算最小分母与指数条件 |
| 局部无解 | 156,895,821 | 只给出直接禁列，另行枚举 |
| 位移域判空 | 160,942 | 以不等式的非负组合导出矛盾 |
| 位移范围 | 18,523,373,284 | 分别核对上下界及所需的严格性 |

各行的计数单位不同。表中局部无解对应 `Paired.failed`，表示原程序判为无解、复核程序也证实无解的次数。空间检验占 156,402,045 次，前置检验占 493,776 次。另有[292 个比值矩形](audit/tilt.txt)在八轮之前单独通过。对不同编译环境生成的新分割树，须核验所有初始角带。试探顺序改变可以产生不同的证书清单和叶数。

## 从单题资料包重验

解压“正十三边形五等分-证明与复算.zip”，进入 `tridecagon-five` 目录。先验文件清单，再核对存档。本章开头的从头复算命令也可以在这里执行。

~~~sh
python3 -I -S -B five/thirteen/book/bundle.py --tree
python3 -I -S -B five/thirteen/audit.py
~~~

如另有“正十三边形五等分-分割树.zip”，可将它放入解压目录内的 `output` 子目录。运行下列命令可跳过搜索，直接重验三类分割树。需约 3 GB 临时空间。混合型和前置引理按前文另验。文件位置和可选参数见[打包和重放说明](../../five/thirteen/book/README.md)。

~~~sh
python3 -I -S -B five/thirteen/review/tree_archive.py --check /tmp/p13-read --jobs 4
~~~

**证据范围。** 逐带文件和摘要可用来查找具体计算。混合型的约束来源仍要结合[几何推导](../../five/thirteen/混合型.md)、[整数步引理](../../five/thirteen/整数步.md)与[数值误差说明](../../five/thirteen/计算说明.md)核读。全稿尚未由证明助手完整核验，也尚待独立审阅。

