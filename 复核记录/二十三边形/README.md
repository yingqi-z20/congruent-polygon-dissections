# 正二十三边形全等五分的复核记录

[研究索引](../../five/prime/README.md) · [旋转伙伴](../旋转伙伴/README.md) · [保向非等差](../素数边/README.md)

以下结果只处理各自分支。完整的五等分问题还需排除六阶实位移和混合非等差。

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

## 第十二阶段的交接

截至 2026-12-29 16:36 UTC，本地连续核对到阶段 11，保留 669 行、1,140 段。远端第 12 阶段的顶点集和输入摘要已比对，本轮输出尚未计入。它可直接从已存的第 11 阶段重算。

~~~sh
python3 -B five/twentythree/advance.py tmp/source23 \
  --resume 复核记录/二十三边形/fine/stage11.txt \
  --out tmp/narrow23 --last 12 --fast --jobs 22
~~~

只有同时取得完整的 forms.txt、input.txt、summary.txt、group12.txt 和 stage12.txt，且通过阶段连续性检查，才可把本轮并入上表。出现末轮未决提示时仍须逐一处理保留的方向段。
