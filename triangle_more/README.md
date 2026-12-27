# 正三角形等分交接索引

> 研究稿，未经同行评审 · [结果导读](../RESULTS.md) · [复核范围](../VERIFICATION.md) · [在先工作](../PRIOR-ART.md)

2026 年 12 月 27 日收尾。这里允许每份是有限个有内部的闭多边形的并，整份由一个等距运动搬动，内部两两不交。下列结果是研究手稿，程序只核验明确写出的有限计算，尚未经过同行评审或形式化验证。没有据此主张文献优先权。

## 已有证明或精确证书

| 结论 | 必读文件与范围 |
|---|---|
| 正三角形能分成任意正的 3 的倍数份 | [奇数倍证明](result/证明.md)与[偶数倍证明](result/double/证明.md)。前者给出有限改写，后者再用一张固定的 48 阶拼图和平方数细分。|
| 坐标与复算 | [压缩坐标说明](result/coordinates/README.md)及整个 [coordinates](result/coordinates/) 与 [double](result/double/) 目录。已附 9 至 63 的十个奇数倍样例，另附 21 与 42 份共用的短证书。大例子按三角室查询，不必展开全部坐标。|
| 固定一条中线和它的垂线，只允许平移、关于这两条轴反射或半转再平移 | [两轴定理](result/axes.md)给出充要条件 $k=h^2$ 或 $2h^2$。|
| 非平方份数必有两份在顶角处由母图对称联系 | [对称伙伴定理](result/partners.md)，不要求各份连通。|
| 正三角形没有保向七等分 | [全证明入口](../triangle7/direct.md)。本目录的关键材料为 [odd7](result/odd7.md)、[infinite7](result/infinite7.md)、[有限角工具](result/finite-tools.md)、[初步分类](result/finite-classes.md)、[三项与四项](result/finite34.md)、[小阶](result/finite7/README.md)、[阶数界](result/limit7/README.md)、[降维](result/reduce7.md)、[大阶](result/angular/README.md)、[六重对称](result/sixfold.md)及[同一比值的外层](result/paired/peak-equal.md)。完整论证还需保留相邻的 triangle7 目录。|

[解析证明](result/解析证明.md)与 [appendix](result/appendix/) 供比较其他路线。[一般正多边形的朝向条件](result/all-angles.md)为补充推导，没有按新解计数。

## 允许反射的七等分仍未解决

记 $H$ 为相对运动的线性部分所生成的群中的旋转子群。本目录在反射情形的主要成果是以下必要条件。

* $H$ 必含半转或三阶旋转。证明依次为 [odd](result/reflect/odd.md)、[flat](result/reflect/flat.md)、[narrow](result/reflect/narrow.md)、[lift](result/reflect/lift.md)、[large](result/reflect/large.md)。引用的局部维数论证见 [orientation 第九节](../oddsmall/orientation.zh.md)。
* 若 $H$ 无三阶旋转，则由[无限角排除](result/reflect/infinity.md)和[偶数阶归约](result/reflect/even.md)知 $H=\mu_m,\ 10\mid m,\ 3\nmid m$，常数矩阵的行列式 $D_0=0$。排除 $D_0\ne0$ 的顺序为 [valuation](result/reflect/valuation.md)、[quotient](result/reflect/quotient.md)、[bounds](result/reflect/bounds.md)、[final](result/reflect/final.md)、[eight](result/reflect/eight.md)。[完整复算日志](trials/reflect/verify.log)末尾为 OK。
* [奇异频率与顶角归属](result/reflect/singular.md)是最近补入的推导，前两节尚待独立复核。去掉中线伙伴后五个带符号的旋转比值生成阶数为 $f$ 的群，常数矩阵的奇异频率只占模 $f$ 的四个剩余类，三个母图顶角各只有一个所有者。此处 $f$ 以该文开头的 $p_i/p_0$ 定义，带符号的是消失和中的项。该文第 3 节记录 $f=10$ 且余下五个运动均保向时的低维参数，含[七条待检查的直线](trials/reflect/ten.log)。直线枚举和几何试验只供探索，未排除这些候选。
* 若 $H$ 含三阶旋转并且无限，[无限角第一节](result/reflect/infinity.md)给出自由角度上的 Laurent 恒等式 $\Delta_1=0$，没有完成一般排除。含三阶旋转且有反射的有限群请参见 [triangle7 目录](../triangle7/README.md)。

上述条件不解决正三角形 7、11、13、14 等份数的一般问题。后续可分别从[奇异块](result/reflect/singular.md)和[模 7 核维数下界](result/reflect/incidence.md)继续分析无三阶旋转的情况。

## 复算命令

以下从本索引所在目录运行，保留 Python 及 C++ 断言。前一段仅需 Python 3.10 以上标准库。

~~~sh
(cd result/coordinates && python3 -B verify.py 33.txt.gz && python3 -B tests.py --all-cells)
(cd result/double && python3 -B check.py && python3 -B tests.py && python3 -B query.py 42 --base short21.txt.gz)
python3 -B result/terminal.py
python3 -B result/reflect/quintet.py
~~~

下一段使用 C++17、Python 3.12、python-flint 0.9.0 和 NumPy 2.5.5。环境变量 PYTHON 可选用已有解释器。大阶枚举需要一个新的输出目录。四组命令分别对应无三阶旋转、保向小阶、保向阶数界及保向大阶的计算，完整保向证明另有 [triangle7 复算清单](../triangle7/direct.md)。

~~~sh
export PYTHON=python3
(cd result/reflect && sh verify.sh)
out=$(mktemp -d)
(cd result/finite7 && c++ -std=c++17 -O3 enumerate.cpp -o "$out/a" && "$out/a" > "$out/angles" && "$PYTHON" -B angles.py < "$out/angles" > "$out/types" && cmp types.txt "$out/types" && "$PYTHON" -B check.py < "$out/types")
(cd result/limit7 && c++ -std=c++17 -O3 powers.cpp -o "$out/p" && "$out/p" | "$PYTHON" -B verify.py)
(cd result/angular && sh verify.sh "$out/replay")
~~~

本版收录支撑证明的 result 目录，以及 [十阶试算](trials/reflect/ten.py) 和两份供核对的研究记录。十阶试算请在 triangle_more 目录运行。
