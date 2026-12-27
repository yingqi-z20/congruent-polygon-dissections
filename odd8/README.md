# 正多边形等分研究交接

> 研究稿，未经同行评审 · [结果导读](../RESULTS.md) · [复核范围](../VERIFICATION.md) · [在先工作](../PRIOR-ART.md)

这里把一份理解成有限个闭多边形的并，允许不连通，份与份之间的内部不交。下述九例给出存在性证明和有限核验证书。证书检查实流、路径等有限条件，通用引理仍需阅读其数学证明。最终原型的全部顶点未逐一列出，结果也未经同行评议。

## 1. 已完成的具体问题

|正多边形边数|份数|证明和核验目录|备注|
|---:|---:|---|---|
|9|24|[nine24](nine24/证明.md)|有路径表|
|14|18|[fourteen18](fourteen18/证明.md)|有路径表|
|15|40|[fifteen40](fifteen40/证明.md)|路径由通用引理证明|
|18|15|[eighteen15](eighteen15/证明.md)|仅用保向等距变换|
|18|21|[eighteen21](eighteen21/证明.md)|有路径表|
|18|22|[eighteen22](eighteen22/证明.md)|有路径表|
|20|25|[twenty25](twenty25/证明.md)|仅用保向等距变换|
|20|28|[twenty28](twenty28/证明.md)|有路径表|
|21|56|[twentyone56](twentyone56/证明.md)|路径由通用引理证明|

除 40、56 份超出[初始题表](../baseline/initial.csv)列范围外，其余七格在表中均为未定。题表状态不说明文献优先权。

**必需文件。** 保留每一例目录内的证明、Python 文件和数据表。有压缩权表的例子可直接读取压缩文件。共同的数学依据见[精确配平判据](../families/精确配平判据.md)、[整格坐标](../families/整格坐标.md)、[整数化](../families/整数化.md)。部分例子还用[凹口的整数关系](凹口的整数关系.md)或[奇数三倍边数的路径](奇数三倍边数的路径.md)，具体引文在各篇中。

**逐例重放。** 从 odd8 目录运行下面的命令。需启用断言的 Python 3.10 或更新版本，仅用标准库。要查单格，只取对应目录即可。

```sh
set -e
for d in nine24 fourteen18 fifteen40 eighteen15 eighteen21 eighteen22 twenty25 twenty28 twentyone56
do
    (cd "$d" && python3 -B verify.py)
    if test -f "$d/routes.py"
    then
        (cd "$d" && python3 -B routes.py)
    fi
done
```

其中 fourteen18、eighteen15、eighteen21、eighteen22、twenty25、twenty28 的 verify.py 还可加 `--slow`，按各文所述作逐室检查。已留存的慢速输出及收尾时重跑的路径记录在[复核记录](复核记录/)中。

## 2. 条件结论和可继续的位置

- [奇数三倍边数的路径](奇数三倍边数的路径.md)给出 $n=3d\ge15$ 为奇数时的路径和 $8d$ 等分充分条件。这里有 $d=5,7$ 两份具体正流证书，$d=3$ 另证。本引理本身还没有覆盖全部 $d$。
- [截距图](截距图.md)给出投影线容量、强制零项和中心面积的必要条件。[双环的算术](双环的算术.md)给出一族整数关系，并用单位圆点的有限 Hall 障碍严格排除正二十二边形 26 等分的六组特定图参数。
- **正二十二边形 26 等分仍未解。** [paired22](paired22/README.md) 的两张不同候选图都已满足路径和整数条件。层差 4、5 的路径表各有 164、269 个叶三角形。下一步要解该文第 3 节两条方程，得到所有合法边上有严格余量的实流。已试的有限网格都没有给出这项证书。
- **正二十六边形 30 等分、正十八边形 16 等分** 在本分支只有探索性计算。本版仅保留与严格检验有关的脚本。不能从特定图、网格失败推断份数不可能。

前两组局部核验分别运行以下命令。两条命令通过也不会证明 26 等分。

```sh
python3 -B work2m/orbit_exact.py
python3 -B paired22/routes.py
```

## 3. 搜索材料与已知限制

[flowtool](flowtool/README.md) 是可复用的大矩阵求解脚本。weight 表已经随证明保存，核验证书不需重新搜索。若研究 20 边形 28 份的权表生成，请按该目录文档运行。

正二十二边形的探索脚本从 odd8 目录使用。需要带 NumPy、SciPy 的 Python 和 C++17，搜索过程中可能占用较多内存。以下仅列候选和失败网格的重建入口。p241 的第 0、1 项分别为层差 5、4。网格前缀应另取新名以保留旧记录。

```sh
python3 work2m/mk_paired.py 11
c++ -std=c++17 -O3 work2m/diagnose.cpp -o diagnose11
c++ -std=c++17 -O3 projected.cpp -o projected
sh work2m/pairjob.sh 11 p241 0 1.4 2 trial22
sh work2m/axisjob.sh 11 p241 0 6 7 2 trial22axis
```

两个 sh 脚本内的 Python 解释器路径沿用研究环境，换机器时需改为自己的解释器。work2m/flags 则是最后试过的端点变量方法，样本尚未配平。所有这些搜索均使用浮点近似，不作为数学证明。

本地生成的可再生中间矩阵、二进制程序和旧日志移至 `_cache/`，约 10 GB，已从 Git 默认收录中排除。这个目录不属于核验所需材料，也不需要随论文打包。
