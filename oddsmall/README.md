# 正七边形能否五等分

> 本页保留早期归约和当时的进度。最新结论见[七边形 Lean 总证明](../heptagon5/README.md)及[十一、十三边形证明稿](../five/README.md)。

[交接索引](交接.md) 汇总正七、十一、十三边形的结论范围、断点与复核命令。

这里的每一份都是有限个闭多边形的并，允许不连通与孔洞。五份内部两两不交，并集为整个正七边形。全等允许反射。只需考虑各份二维内部的闭包，因为它们的并仍为母图，取闭包也保留全等关系。

**本文证明草稿的结论为不能五等分。** 计算检验已通过，结论的适用范围限定为上面的有限多边形模型。

## 阅读顺序

[分支总表](分支总表.md) 说明证明状态和全部依赖。先读 [共同归约](orientation.zh.md) 的第五节、第九节，掌握母图对称伙伴和端点矩阵核维数下界，再按总表选择分支。旋转伙伴分支另见 [定理 R](../seven/证明.md)。两支共用的计算包括定理 8、12 和 14。本文目录的英文文件名仅用来缩短交叉引用，说明正文均为中文。

| 结果 | 主文 | 本目录复核项目 |
|---|---|---|
| 定理 1 至 12 | [定向与角度群](orientation.zh.md)、[三加二分组](cluster.zh.md) | orbit、cluster、m28 |
| 定理 13 至 16 | [六阶与九阶同心组](cluster.zh.md)、[四十二阶](m42.zh.md)、[直到 2940 阶](more.zh.md) | six、nine、m42、more、identities |
| 定理 17 至 19 | [大阶数](large.zh.md)、[共同中心](center.zh.md)、[六阶实位移](offset.zh.md) | offset |
| 定理 20 至 23 | [线性张成](span.zh.md)、[等差角](corners.zh.md)、[小阶等差角](ap.zh.md)、[保向非等差](gap.zh.md) | span、ap、gap |
| 定理 24 至 27 | [混合小阶](smallmix.zh.md)、[短弧](shortarc.zh.md)、[弦](chord.zh.md)、[负半轴](negative.zh.md) | smallmix、chord、negative、half |
| 定理 28、29 | [正半轴](positive.zh.md)、[连续顶点](sectors.zh.md) | positive、sectors、identities |

其中 cluster 单独复算 orbit 的一个离散子情形。identities 的符号推导和 constants 的有理数不等式检验便于查错，在正文中也可直接验算。

## 复核环境

本目录实测 Python 3.12.16、Apple clang 21.0.0，脚本依赖的版本见 [requirements.txt](requirements.txt)。C++17 编译器须支持有符号 128 位整数。Python 的断言参与验证，请勿禁用断言。为减少环境差异，建议使用独立的 Python 环境。下列命令均在本目录运行。

~~~sh
python3 -m pip install -r requirements.txt
python3 replay.py --save /tmp/replay-seven-mirror
python3 -B ../seven/verify.py
~~~

[replay.py](replay.py) 默认串行重算本目录的正七边形复核项目，C++ 二进制及中间数据先写到独立临时目录。可设置环境变量 CXX 或传入参数 --cxx 选择编译器。--save 仅保存通过检验的项目。最后一条命令复算旋转伙伴分支，详见 [定理 R 的复核说明](../seven/证明.md)。

* 使用 `python3 replay.py --quick` 跳过耗时最长的 offset。其余项目按完整路径重算。可加 --ubsan 编译时开启未定义行为检查。
* 使用 `python3 replay.py --only m28 m42 more` 仅重算所列项目。命令行选项 --help 给出项目名。
* 使用 `python3 replay.py --only offset` 单独计算定理 19。完整计算需数小时。按 [该节末的命令](offset.zh.md) 可独立复算某个角带。
* 使用 `python3 replay.py --check-logs certificates` 只检查 [存档日志](certificates/) 的项目、编号和计数结构。此命令无需第三方库，不能代替重算。

日志中的比例区间、主元提议和树的规模可能受程序版本与近似选点影响。m42、more 的近似值只用来选择候选主元，最后必须由 Arb 区间给出严格判定。各整数区间程序只在能够推出矛盾时丢弃参数盒，存在未决盒就失败。原始验证程序会重建和核验运行时的局部冲突证书，存档保留汇总日志及 m28、m42、more 用到的中间表，不单独保存每一棵递归树。上述命令都没有联网步骤，安装依赖除外。

论证含人工证明与计算机辅助的穷尽检验，目前为研究草稿，尚未经同行评审或形式化验证。

## 更大素数边形的五等分

以下另列反射伙伴分支的扩展结果。它们未纳入正七边形的 replay.py，分别按各篇末尾的命令复算。

* [定理 30、31](prime.zh.md) 给出素数 $p\ge11$ 的角度分类和阶数限制。[定理 32](reflection.zh.md) 对 $6p$ 阶例外作进一步消元，余下情形都同时具有母图旋转伙伴。该证明使用 [旋转伙伴](../five/旋转伙伴.md) 中的分块方法与脚本。
* [定理 33、34](direct11.zh.md) 给出三同心放置的一般张成和空隙限制，排除正十一边形中三个保向角非等差的情形。[定理 35](prime_ap.zh.md) 再排除该正十一边形的三同心等差角，含混合正反向的情况。
* [定理 36](direct13.zh.md) 排除正十三边形中三同心保向角非等差的情形。
* [定理 37](chord11.zh.md)、[引理 38](mixed11.zh.md) 和 [定理 39](negative11.zh.md) 一起排除正十一边形混合放置中的零中心及全部负中心。正中心续由[顶点分类](../five/mixed/证明.md)与[末两组命题](../five/positive/证明.md)排除。

正十一边形的各分支汇合为[定理 40](../five/十一边形.md)，附[全链复算入口](../five/replay11.py)。正十三边形的各分支汇合为[定理 41](../five/十三边形.md)，包括新的[等差角](../five/thirteen/等差角.md)与[混合非等差角](../five/thirteen/混合型.md)检验，附[复算记录](../复核记录/十三边形/README.md)。其他边数的适用范围见[五等分专题](../five/README.md)。
