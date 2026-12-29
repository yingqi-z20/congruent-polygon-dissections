# 正十九边形全等五分的复核记录

[主稿](../../five/十九边形.md) · [共同旋转与八个例外](../旋转伙伴/README.md) · [程序和几何归约](../../five/nineteen/README.md) · [末轮推导](../../five/nineteen/末轮.md)

所有命令从项目根目录运行。使用 Python 3.11 以上、C++17 和有符号及无符号 128 位整数支持。不要使用 Python 的优化模式。下面运行器默认启用未定义行为检查。日志核对与计算重放的范围不同。

## 1. 核对已有清单

~~~sh
python3 -B five/nineteen/audit.py
python3 -B five/nineteen/constants.py
python3 -B five/nineteen/turn.py
python3 -B five/nineteen/check_labels.py
python3 -B five/nineteen/check_walk.py
~~~

[记录核查](记录核查.log)核对三类角带、两种非等差角的顶点集合、所有入选轮次的摘要、各组输入数和未决区间数。包括从第 1 轮到第 2 轮的逐集合展开，及末轮输入与两个输出的对应。此核查不运行各轮的几何搜索。后四条命令分别核对常数、[临界角](临界角.txt)、[名义角权重](余数权重.log)和[直线上路径](路径核验.log)。

## 2. 固定分组与等差角

| 分支 | 角带 | 参数盒或叶数 | 证书计数 | 清单 |
|---|---:|---:|---:|---|
| 三阶 | 16 | 38,503,403 | 111,402 | [逐带](h3.txt) · [复算](h3check.log) |
| 六阶实位移 | 384 | 674,604,919 | 5,394,936 | [逐带](offset.txt) · [日志](offset.log) |
| 等差角 | 2,496 | 426,598,505 | 21,538,355 | [逐带](ap.txt) · [分组](ap_summary.txt) · [日志](apcheck.log) |

六阶报告 made 是生成的证书次数，含对较小探测盒有用的记录，不能将它解释为互不重叠的区域数。$\beta=0$ 时重心证书计入 made，但程序只逐类打印有尝试计数的类，故细项之和可小于 made。

~~~sh
R=$(mktemp -d)
python3 -B five/nineteen/h3.py --jobs 16 --out "$R/h3"
python3 -B five/nineteen/bands.py offset --jobs 24 --out "$R/offset"
python3 -B five/nineteen/bands.py ap --jobs 24 --out "$R/ap"
python3 -B oddsmall/prime_ap_log.py "$R/ap/ap.txt" 19
~~~

各任务的进程数可调整。等差角 $h=15,18$ 各一个临界角带使用[补充判据](../../five/nineteen/临界角.md)。[四条带的 GCC 输出](ap_gcc.txt)与原表对应条目相同。[另一组检验](ap_field.txt)用[原型顶点判据](../../five/prime/ap/README.md)单独处理这四条带，细分计数可以不同。可按下列顺序运行。

~~~sh
python3 -B five/prime/ap/run.py 19 --build --out "$R/apfield"
"$R/apfield/checker" 15 1 0 13
"$R/apfield/checker" 18 1 0 1
"$R/apfield/checker" 18 1 0 13
"$R/apfield/checker" 18 1 1 1
~~~

## 3. 两类非等差角

保向型有 6 组、16 个顶点集合，[Clang](direct/summary.txt)与 [GCC](direct_gcc/summary.txt) 记录相同。第 6 轮清零，共 4,201,181 个平移分支节点。

混合型有 72 组、2,224 个顶点集合。下面的输入、输出计量的是角域记录数，每条可含一个或多个方向带。种子轮从分组直接起步。第 2 轮为每种顶点集合分别检验输入。第 6 至 9 轮记录数上升，是由于分割一个角域可以得到多个新的未决子域。

| 轮次 | 程序 | 输入 | 余下 | 方向带 | 存档 |
|---:|---|---:|---:|---:|---|
| 0 | sweep | 72 组 | 100,094 | 100,094 | [种子](mixed/stage0.txt) |
| 1 | sweep | 100,094 | 21,761 | 60,676 | [输入展开前](mixed/stage1.txt) |
| 2 | word | 99,700 | 38,799 | 95,515 | [守恒词](word/summary.txt) |
| 3 | fast | 38,799 | 5,484 | 10,685 | [相邻层](walk/summary.txt) |
| 4 | fast | 5,484 | 4,709 | 11,365 | [相邻层](walk/summary.txt) |
| 5 | tag | 4,709 | 2,621 | 5,452 | [整数权重](tag/summary.txt) |
| 6 | tag | 2,621 | 3,597 | 7,140 | [整数权重](tag/summary.txt) |
| 7 | tag | 3,597 | 5,230 | 9,712 | [整数权重](tag/summary.txt) |
| 8 | tag | 5,230 | 7,018 | 12,881 | [细分](fine/summary.txt) |
| 9 | tag | 7,018 | 9,026 | 16,837 | [细分](fine/summary.txt) |
| 10 | reduced | 9,026 | 663 | 3,225 | [反射条件](reduced/summary.txt) |
| 11 | drift | 663 | 435 | 617 | [外圈半径](drift/summary.txt) |

[mixed 中原来的第 2 轮](mixed/summary.txt)仅供效果比较。实际链采用 word 下的第 2 轮，输入均来自 mixed 下的第 1 轮。分段重放时，运行器把上一轮的带摘要记录写入 input.txt。编译时各阶段只启用对应的必要条件。fast.cpp 指几何检查次序的优化，与关闭运行时检查的命令行选项不同。

~~~sh
R=$(mktemp -d)
python3 -B five/nineteen/replay.py --direct --last 6 --jobs 8 --out "$R/direct"
python3 -B five/nineteen/replay.py --sequence --last 11 --jobs 32 --out "$R/mixed"
python3 -B five/nineteen/audit.py --mixed "$R/mixed"
python3 -B five/nineteen/finish.py "$R/mixed/stage11.txt" --jobs 4
~~~

第二条命令到达指定的 435 条记录时只报告存档，不能在这里结束证明。第三条命令逐字节比较从第零轮起的连续前缀，打印末轮编号，比较完整重放时需达到 11。最后一条才检查余下的 617 带。重放时更换编译器可加 --cxx 参数。历史慢任务的 CPU 用时不参与比较。

本次另用开启未定义行为检查的两种编译环境做了[整链复算](整链复算.log)。从种子轮重新生成到第 10 轮使用 Linux GCC，第 11 轮从该次新算的第 10 轮文件接续，使用 Mac Clang。第 0 至 11 轮的分组、未决清单和不含计时的摘要都与存档逐字节相同。以新算的第 11 轮清单为输入重放末轮，所得输出也与下节存档逐字节相同。两段使用的几何算法相同。

## 4. 从第十一轮存档单独核验最后一步

~~~sh
python3 -B five/nineteen/finish.py 复核记录/十九边形/drift/stage11.txt --jobs 4
~~~

[末轮输入](drift/stage11.txt)的 SHA-256 为
~~~text
ac00e8778d39d8b64f441bfe5fd06a3cbfaeb108e55bcb76c51fc1af91283c5f
~~~

[本机 Clang](末轮.txt)与 [Linux GCC](末轮_gcc.txt) 输出逐字节一致。含[整数权重](局部权重.txt)、[平移链](平移链.txt)、[五维检验](归一化.txt)及两项按域进行的几何检验。五项合计 617 带，无未决。

独立枚举顶点集合、两个编译器和不同检验次序能发现一部分错误。计算程序共享几何归约、投影界与部分底层代码。整个命题仍待独立复核。
