# 证明详解 · 按问题核对

[打开 84 页详解](正七边形全等五分的证明详解.pdf) · [可检索的数学正文](../../证明详解.md) · [Lean 声明及行号](声明索引.md) · [20 页图文导读](../review/正七边形全等五分不可行的形式化证明.pdf) · [专题首页](../../README.md) · [复核报告](../../核验记录.md)

这两册说明同一个 [Lean 定理](../../formal/Hepta/DualAll.lean)。建议初读者先看短册第 3 页的题意，再按下表进入详解。详解中的图仅用于说明符号和推导。完整的有限表、逐项消元和整数证明项保存在单题工程。两册均可直接阅读，打印时使用 A4，页码从封面起算。

## 从疑问定位推导

|要核对的问题|短册页码|详解页码|详解章节|源码入口|
|---|---:|---:|---|---|
|每份可以分成几个连通分支吗？是否允许翻面？|[3](../review/正七边形全等五分不可行的形式化证明.pdf#page=3)|[4 至 5](正七边形全等五分的证明详解.pdf#page=4)|[01　定义与等价表述](../../证明详解.md#s01)|[Basic](../../formal/Hepta/Basic.lean) · [Regions](../../checkpoint/replay/Regions.lean)|
|如何从真实分割得到对称伙伴？接缝上的端点为何能相消？|[4](../review/正七边形全等五分不可行的形式化证明.pdf#page=4)|[6 至 10](正七边形全等五分的证明详解.pdf#page=6)|[02 至 03　对称伙伴与全保向](../../证明详解.md#s02)|[Partner](../../formal/Hepta/Partner.lean) · [Direct](../../formal/Hepta/Direct.lean)|
|同向相对旋转为什么有有限阶，且阶数是七的倍数？|[4 至 5](../review/正七边形全等五分不可行的形式化证明.pdf#page=4)|[11 至 16](正七边形全等五分的证明详解.pdf#page=11)|[04 至 05　有限阶与顶点张成](../../证明详解.md#s04)|[FiniteAngles](../../formal/Hepta/FiniteAngles.lean) · [SevenDivides](../../formal/Hepta/SevenDivides.lean)|
|什么条件下特化后仍有核维数下界？|[5](../review/正七边形全等五分不可行的形式化证明.pdf#page=5)|[17 至 23](正七边形全等五分的证明详解.pdf#page=17)|[06 至 07　端点理想与例外字符](../../证明详解.md#s06)|[RankTheorem](../../formal/Hepta/RankTheorem.lean) · [NoThird](../../formal/Hepta/NoThird.lean)|
|28 阶怎样选有限域投影？四步传递如何给出矛盾？|[6](../review/正七边形全等五分不可行的形式化证明.pdf#page=6)|[24 至 25](正七边形全等五分的证明详解.pdf#page=24)|[08　有限域投影与传递](../../证明详解.md#s08)|[SymmetricProjection](../../formal/Hepta/SymmetricProjection.lean) · [Exclude28](../../formal/Hepta/Exclude28.lean)|
|旋转伙伴为什么给出公周期 42？26 个角型从哪里来？|[6 至 7](../review/正七边形全等五分不可行的形式化证明.pdf#page=6)|[26 至 29](正七边形全等五分的证明详解.pdf#page=26)|[09 至 10　周期与规范角型](../../证明详解.md#s09)|[RotationOrder](../../formal/Hepta/RotationOrder.lean) · [Run42](../../formal/Hepta/Run42.lean) · [角型复算表](../../checkpoint/replay/42周期表复核.md)|
|怎样从幂级数核提取四阶矩，再限制平移？|[7](../review/正七边形全等五分不可行的形式化证明.pdf#page=7)|[30 至 35](正七边形全等五分的证明详解.pdf#page=30)|[11 至 13　频率和矩方程](../../证明详解.md#s11)|[JetFour](../../formal/Hepta/JetFour.lean) · [EdgeCross](../../formal/Hepta/EdgeCross.lean)|
|角型中连续变化的位置怎样全部处理？|[7](../review/正七边形全等五分不可行的形式化证明.pdf#page=7)|[36 至 42](正七边形全等五分的证明详解.pdf#page=36)|[14 至 16　区间、轨道与最后两型](../../证明详解.md#s14)|[LineProof](../../formal/Hepta/LineProof.lean) · [Exclude42](../../formal/Hepta/Exclude42.lean)|
|反射伙伴为何迫使三个方向出现共同中心？|[8 至 9](../review/正七边形全等五分不可行的形式化证明.pdf#page=8)|[43 至 50](正七边形全等五分的证明详解.pdf#page=43)|[17 至 20　正三角形与矩阵族](../../证明详解.md#s17)|[ForceTriangle](../../formal/Hepta/ForceTriangle.lean) · [OffsetKernel](../../formal/Hepta/OffsetKernel.lean)|
|角度如何用有界实参数表示？相对三阶怎样排除？|[9](../review/正七边形全等五分不可行的形式化证明.pdf#page=9)|[51 至 52](正七边形全等五分的证明详解.pdf#page=51)|[21　最近方向与插值](../../证明详解.md#s21)|[ArcApprox](../../formal/Hepta/ArcApprox.lean) · [NoThree](../../formal/Hepta/NoThree.lean)|
|如何处理没有预设上界的相对阶？|[10 至 11](../review/正七边形全等五分不可行的形式化证明.pdf#page=10)|[53 至 60](正七边形全等五分的证明详解.pdf#page=53)|[22 至 25　等差角与公共空弧](../../证明详解.md#s22)|[FreeSlice](../../formal/Hepta/FreeSlice.lean) · [ProgressAll](../../formal/Hepta/ProgressAll.lean)|
|混合定向剩余的高阶情形在哪里排尽？|[11](../review/正七边形全等五分不可行的形式化证明.pdf#page=11)|[61 至 69](正七边形全等五分的证明详解.pdf#page=61)|[26 至 29　短弧、支撑与顶点表](../../证明详解.md#s26)|[MixCases](../../formal/Hepta/MixCases.lean) · [NoHub](../../formal/Hepta/NoHub.lean)|
|只剩相对六阶，为什么还要处理位移？|[12 至 13](../review/正七边形全等五分不可行的形式化证明.pdf#page=12)|[70 至 73](正七边形全等五分的证明详解.pdf#page=70)|[30 至 31　消元、行和与格点差分](../../证明详解.md#s30)|[HexAligned](../../formal/Hepta/HexAligned.lean) · [OffCenter](../../formal/Hepta/OffCenter.lean)|
|怎样用整数控制连续区间和等号？|[13 至 15](../review/正七边形全等五分不可行的形式化证明.pdf#page=13)|[74 至 77](正七边形全等五分的证明详解.pdf#page=74)|[32 至 33　脚本与加权不等式](../../证明详解.md#s32)|[OffChord](../../formal/Hepta/OffChord.lean) · [OffSplit](../../formal/Hepta/OffSplit.lean)|
|怎样核对一片实际叶子，删去一项权重会怎样？|[16](../review/正七边形全等五分不可行的形式化证明.pdf#page=16)|[78 至 80](正七边形全等五分的证明详解.pdf#page=78)|[34　五对端点行和两次复算](../../证明详解.md#s34)|[LeafRows](../../checkpoint/replay/LeafRows.lean) · [整数复算](../../checkpoint/replay/leaf_numbers.py)|
|22 个角带如何覆盖整个模型？怎样确认没有残留前提？|[17 至 18](../review/正七边形全等五分不可行的形式化证明.pdf#page=17)|[81 至 82](正七边形全等五分的证明详解.pdf#page=81)|[35　全体根命题及总定理](../../证明详解.md#s35)|[OffGoal](../../formal/Hepta/OffGoal.lean) · [DualAll](../../formal/Hepta/DualAll.lean)|
|哪些计算值得信任？用什么命令重建？|[18 至 20](../review/正七边形全等五分不可行的形式化证明.pdf#page=18)|[83 至 84](正七边形全等五分的证明详解.pdf#page=83)|[36　声明、依赖与重建](../../证明详解.md#s36)|[目标检查](../../formal/GoalCheck.lean) · [复核步骤](../../checkpoint/replay/README.md)|

[声明索引](声明索引.md)把 36 章的 306 条记录定位到源文件、行号和实际引用路径。书中有多个同名的短称，例如第 14 章与第 33 章的 `Tree.sound`。请按所在章节查询。

表内的页码链接依赖阅读器支持 PDF 的 `#page=` 参数。也可直接打开详解，使用第二、三页目录、六编书签或页脚。正文中每章的“源码对读”给出完整声明名和相对 `formal/Hepta/` 的文件名。查某个声明如何被总证明调用，可在[依赖路径记录](../../checkpoint/replay/paths-apple.log)搜索全名。路径只展示一种调用关系。

## 从数表回到证书

- [详解数表复核](../../checkpoint/replay/详解数表复核.md)核对第 9、20、21、25、27、29 章。可从第 25 章的一片叶子开始，四行相加得到严格矛盾，放宽全部严格条件后零向量即为解。
- [公周期 42 复核](../../checkpoint/replay/42周期表复核.md)按第 10 章的角型分行，重算 15 个代表、两类例外与 26 行规范数据。
- [角带六样例](../../checkpoint/replay/角带六样例.md)对应第 34 章。保留原整数，逐项核对五组端点。

## 重排与核对

[数学正文](../../证明详解.md)同时是排版输入。请在当前目录运行。核对已经生成的 PDF 不会重新编译 Lean。

~~~sh
python3 -B edition.py --check 正七边形全等五分的证明详解.pdf
python3 -B edition.py --output ./details-copy.pdf
pdftoppm -png -scale-to 1100 details-copy.pdf check-page
~~~

- 本次环境为 Python 3.12.16、ReportLab 4.4.10、pypdf 6.21.4、TeX Live 2026、Poppler 26.12.0。重排需 XeLaTeX、`kpsewhich`、ctex、Fandol、Libertinus、Latin Modern、mmap、Adobe GB1 映射和[样式文件](style.tex)中的宏包。两条 Python 命令均会调用 `pdffonts` 和 `pdftotext`。无需网络。
- [排版脚本](edition.py)先核对 36 章、174 处章末引用、上表与声明索引中的页码。它把第 10 章逐行对回 `Run42.lean` 中的 `Hepta.Q42.runs`，把第 34 章的大整数同[样例](../../checkpoint/replay/角带六样例.md)对读并重算一列相消，把第 35 章的树计数同[证明体统计](../../checkpoint/replay/leaf-apple.log)逐行对照。
- [示意图](plates.py)按坐标绘制，复用短册的[绘图函数](../review/diagrams.py)。XeLaTeX 排版两遍后，[字符映射](../review/textmaps.py)为相关中文和数学字体补入 TeX Live 所带的 Unicode 映射。脚本核对 84 页、182 个书签、291 个内部跳转、目录页码、章末引用和算例数字。另用 Poppler 渲染查看分页和公式。
- 省略 `--output` 会写回本目录的成品。`--work` 可指定空目录保存中间产物。排版时间固定。相同环境下两次独立构建逐字节一致。换字体、TeX、Python 包或版式时若页码或取数有变化，需重新检查。`--check` 核对结构及指定摘录，不能单凭它证明 PDF 全文与源码等价。
- 复核合订本中含两册所需的排版材料。数学证据是由 Lean 检查的证明项。表格、插图、额外的整数复算和这些排版检查均不充当数学公理。
