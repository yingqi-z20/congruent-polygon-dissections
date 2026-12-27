# 在先工作与原创性核查

[首页](README.md) · [结果导读](RESULTS.md) · [题表比对](baseline/README.md) · [复核说明](VERIFICATION.md)

核查日期为 2026-12-27。**“新增”指相对[本仓库首版](https://github.com/yingqi-z20/congruent-polygon-dissections/tree/3aafb5bdf28d62e597892eff96509c83c35f427c)新增的材料。** 在下述对照范围内没有找到覆盖 24 个新增正例的独立在先证明。$(15,25)$ 已有公开提及，单独标出。七边形五等分、三角形七等分的两种限制与三值算法未定位到同范围的先行证明。文稿均待审，不能由此认证优先权。

核查分三层。先问此前是否已经证明这个 $(n,k)$ 可行，再问相同运动或相同原型是否公开过，最后检查方法与文字代码的来源。三者可能给出不同答案。已有方法能产生此前未列出的实例，新的坐标也可能只给出已知命题的另一种证明。

## 一　逐项对照

约定一整份由同一个等距变换搬动，允许不连通、反射和共边。对照的是[超理论坛的定义和进展](https://chaoli.club/index.php/12478)与 [dtq1997 的固定版本](https://github.com/dtq1997/polygon-dissection/tree/cca097a75c1275f8a2d561c9a6cfe4070d8b05ca)。逐格状态可用[脚本](baseline/README.md)重算。

### 新增的 24 个具体正例

下表格内的数字是份数，点开[逐项证据](证明目录.md)可核对题号、运动限制和数据。逐项跑了[题表和整除测试](baseline/check.py)，见[结果](audit/baseline.txt)。表中所有题号在上游固定版均为未定，且均未直接满足本节后列的几个常见充分条件。

| 边数 | 新收录的份数 | 在先记录与比较重点 |
|---:|---|---|
| 9 | 21、30 | 需与 9 边形 12 份的棋盘、首版 24 份的分层方案区分 |
| 14 | 18 | 不在 7 的倍数族内。与本项目仍在考察的 30 份分开记录 |
| 15 | 21、25、27 | **25 份已经公开提及**。早先的 12、20 份以及首版 40 份均为不同实例 |
| 16 | 20 | $20/4=5$ 不整除 16。证明另用有限分量 |
| 18 | 15、21、22 | 基线另有 30 份。此次的 15 份为保向构造 |
| 20 | 18、25、28 | 25 份为保向构造，28 份不满足 $7\mid20$ |
| 24 | 18、20、22、28、30 | 不由 12 的倍数族给出。20 份在本项目首版已有整数关系，尚无该完整存在性稿 |
| 30 | 16、18、21、22、25、27 | 分别核对 15 的倍数及 $4a$ 族。22 份还需检查单位权与删去的分量 |

[论坛第 15 楼](https://chaoli.club/index.php/12478)中 Libra 在介绍本项目时点名正十五边形 25 份，并给出本仓库链接。在此次更新前，[首版树](https://github.com/yingqi-z20/congruent-polygon-dissections/tree/3aafb5bdf28d62e597892eff96509c83c35f427c)未附该例的完整证明。故本版记录为“已提及，补入证明和证书”。该帖无法充当独立验证。其余 23 项在所查记录中未发现同题解答。并未为每个例子排除所有可能的变换、细分和未索引来源。

### 首版的六项对照

以下六项已在本项目首版公开，本次仅复核和整合。首版检索时，在列出的外部材料中没有找到同定义同题号的解答。

| 实例 | 直接比较 | 对已有族的检验 | 本项目中可对照的特征 |
|---|---|---|---|
| (10,14) | 题表未定。上游已有同母图的 [12 份](https://github.com/dtq1997/polygon-dissection/tree/cca097a75c1275f8a2d561c9a6cfe4070d8b05ca/decagon-12) | 14 既不整除 20，也不是 5 的倍数或 4 的倍数 | 10 个中心旋转像与平移后的 4 个像，795 行坐标 |
| (12,14) | 题表未定。上游有 [9 份](https://github.com/dtq1997/polygon-dissection/tree/cca097a75c1275f8a2d561c9a6cfe4070d8b05ca/dodecagon)，kermanx 有 [16 份](https://github.com/kermanx/regular-polygon-dissections/tree/b5f1b1c66081ce1ae2e5576de67c051e032a8951) | 14 既不整除 24，也不是 6 的倍数或 4 的倍数 | 8 个中心像与 6 个带平移的像，627 行坐标 |
| (9,24) | 题表未定。[4454aa](https://github.com/4454aa/even-sided-regular-polygons-in-eight/blob/58164fb0e1e9445e7ec496ec8349800b1ea84c4a/proof/proof.tex)讨论过九边形 **12** 份 | $24/4=6$ 不整除 9，24 也不是 9 的倍数 | 三层源区，6 加 18 个像，18 列有理权重 |
| (10,24) | 题表未定。同母图 12 份的公开构造没有附带对其原型的二等分 | 6 不整除 10，24 也不是 5 的倍数 | 内孔为削角二十边形，4 加 20 个像，20 列权重 |
| (15,40) | 份数超出题表。4454aa 文稿举有十五边形 12 与 20 份 | $40/4=10$ 不整除 15，40 也不是 15 的倍数 | 三层源区，10 加 30 个像，30 列权重 |
| (21,56) | 份数超过题表上限。另检索正二十一边形 56 份及 $8n/3$ 族 | $56/4=14$ 不整除 21，56 也不是 21 的倍数 | 三层源区，14 加 42 个像，42 列权重 |

这些整除测试只检查下述已知公式能否直接代入。已有 $k$ 等分不能自动倍增，因为还须把**该构造的一份**二等分。若能给出这种附加构造，也应列为更早解答的线索。

- 径向合并给出 $k\mid2n$。正偶数边形有 $n/2$ 的任意倍数。论坛第 2 楼还转述了 Kuyanov 对奇数边形的 $mnt^2$ 族，份数必为 $n$ 的倍数。参见[论坛更新](https://chaoli.club/index.php/12478)。他的 [Facebook 原帖](https://www.facebook.com/share/p/14yryF6RaSr/)本次未能直接读取，无法排除其中还有未被转述的实例。
- 论坛第 5、6 楼的 wan0201 和 4454aa 均报告了 $a\mid n$ 时的 $4a$ 份。这里核读了 [4454aa 的源稿](https://github.com/4454aa/even-sided-regular-polygons-in-eight/blob/58164fb0e1e9445e7ec496ec8349800b1ea84c4a/proof/proof.tex)和[扇区棋盘](https://github.com/4454aa/even-sided-regular-polygons-in-eight/blob/58164fb0e1e9445e7ec496ec8349800b1ea84c4a/proof/sector3.md)。第 8、9 楼还给出 $3n$、$3n/2$ 的相关构造。两表的 30 项均不直接落在这些族中。程序测试 $k\mid 2n$、$n\mid2k$ 以及 $4\mid k$ 且 $k/4\mid n$。第二式包括 $3n$ 与可取整数的 $3n/2$。
- [Basit 与 Lángi](https://arxiv.org/abs/2109.14264)要求拼块同胚于闭圆盘。[MathOverflow 的另一道题](https://mathoverflow.net/questions/407902)允许各小块分别配对。二者与整份可不连通且必须一起搬动的约定不同。把某个正多边形剪拼成另一个图形的最小片数，同样无法直接回答这里的问题。

## 二　其他结论的归属与保留意见

| 研究方向 | 已有材料 | 对本批工作的判断 |
|---|---|---|
| 正七边形五等分 | [RegThree](https://github.com/dtq1997/polygon-dissection/tree/cca097a75c1275f8a2d561c9a6cfe4070d8b05ca/RegThree)处理三份。[Basit 与 Lángi](https://arxiv.org/abs/2109.14264)研究二、三份拓扑圆盘形拼块。首版已有七边形保向障碍及部分阶数限制 | 新稿补充的是[伙伴两支的合并排除](oddsmall/分支总表.md)。三份的端点方法及下文所列复用代码归原出处。未见同模型的在先完整排除，整条反证仍需独立查验 |
| 正三角形七等分 | [论坛](https://chaoli.club/index.php/12478)讨论了该题。保向且特定有限阶的限制已在首版出现 | [保向任意实角](triangle7/direct.md)和[保持三方向](triangle7/mixed.md)是两项范围不同的加强。未找到相同范围的早期证明。都没有解决可任意翻面的原题 |
| 三值算法与例外上界 | 原题的实闭域枚举给出半判定。首版含充分大参数的几何充分条件 | [按对角线计数](decidability/每条对角线的例外上界.md)给出一个更具体的算法与漏报上界。素数计数、整除判据和实代数工具都有先例。未认定辅助估计为新方法 |
| 三等分、四等分 | [dtq1997 的三等分判据和普遍四等分](https://github.com/dtq1997/polygon-dissection/blob/cca097a75c1275f8a2d561c9a6cfe4070d8b05ca/README.zh-CN.md)已有公开 Lean 工程 | 本项目的再证明不计新解。四等分的[参数问题](decidability/奇数边形四等分的参数谱.md)和[见证规模](decidability/四等分的片数上界.md)沿用其指定运动与图论引理。原 Lean 工程并未验证这些推广 |
| 正三角形 $3m$ 份 | [Patrakeev 的 5 份](https://doi.org/10.4169/amer.math.monthly.124.6.547)，[2020 年的 10、15、30 份](https://kvantik.com/issue/pdf/2020-08.pdf#page=30)，[非连通版本讨论](https://math.stackexchange.com/questions/1838617)。[2020 年另一提问](https://math.stackexchange.com/questions/3629005)已提及 3 的倍数，所见回答给出径向和平方细分。基线已列 21 份 | 不把倍数陈述或这些特例认领为首创。可比较的内容在[两个棋盘的证明](triangle_more/result/证明.md)、[48 阶拼图](triangle_more/result/double/证明.md)与可查询的压缩证书。未定位到相同的通用证明 |
| 正六边形 $ts^2$ 份 | [Kuyanov 的 5、7 和偶数份](https://kvantik.com/issue/pdf/2025-05.pdf#page=10)，[SAT 项目](https://github.com/kuyanov/mathpuz-solver/tree/af5fbe3f1d1d77409af27975aac7d7d352e063c1/shape-dividing)，[Sicherman 的最小六边形汇编](https://sicherman.net/mhexagons/)及 [Knecht 的六格螺旋 OEIS A394447](https://oeis.org/A394447)。25 份在题表中已知 | 既有拼块和个别尺寸不计首创。要比较的是[固定环带递推与连通细分](hexagon/squares.zh.md)的全称结论。未查清所有拼块爱好者资料，优先权保留 |
| 正 $6a$ 边形 $10a$ 份 | 题表已列 $(6,10),(12,20),(18,30)$。五格棋盘直接受 4454aa 的[三格棋盘](https://github.com/4454aa/even-sided-regular-polygons-in-eight/blob/58164fb0e1e9445e7ec496ec8349800b1ea84c4a/proof/sector3.md)启发 | 可能的增量是统一构造和受限模型的分类。前三格不计新解 |
| 匹配与取整 | [可测化圆为方](https://doi.org/10.4007/annals.2017.185.2.6)、[Borel 化圆为方](https://arxiv.org/abs/1612.05833)、[Bowen、Kun、Sabok 的流取整](https://arxiv.org/abs/2212.03785)、[低复杂度剪拼](https://arxiv.org/abs/2601.19039)和 [OddFour](https://github.com/dtq1997/polygon-dissection/tree/cca097a75c1275f8a2d561c9a6cfe4070d8b05ca/OddFour)均为相关先例 | 图匹配、取整和轨道方法都有先例。此处须另审[引理 E](families/整数化.md)如何在指定边集上用有限多边形规则选流。一般 Borel 正则性本身不给出有限多边形分割 |
| 渐近范围与必要条件 | [RegThree 的角点和截距](https://github.com/dtq1997/polygon-dissection/tree/cca097a75c1275f8a2d561c9a6cfe4070d8b05ca/RegThree)、[Lev 与 Liu 的格平移剪拼](https://arxiv.org/abs/1804.09920)是相近工具 | 未定位到与[固定有理比](families/任意有理比例的素数幂.md)、[立方范围](octagon/flow/立方常数.md)、[两轨道主项](even6/两轨道的锐上界.md)、[直径分类](pent6/直径.md)相同范围的结论。这些是待审研究主张，未对每条引理分别主张原创 |
| 判定性 | [实闭域算法综述](https://arxiv.org/abs/1409.1534)、[TOPP 73](https://topp.openproblem.net/p73)及 [El-Khechen 等人的镜像二等分](https://cccg.ca/proceedings/2008/paper32.pdf)是直接背景。[Two Tiling is Undecidable](https://arxiv.org/abs/2506.11628)以两个给定拼块铺无限平面 | 有界片数归约和枚举是标准方法的应用。二等分须对照允许有限多边形并、原型不连通的版本。给定运动下的秩界、区域输入的归约和坐标域保持是待审推广。原题一般可判定性未解决 |

## 三　坐标、程序和文字的来源

[上游十边形核验器](https://github.com/dtq1997/polygon-dissection/blob/cca097a75c1275f8a2d561c9a6cfe4070d8b05ca/decagon-12/certificate.py)与[十二边形核验器](https://github.com/dtq1997/polygon-dissection/blob/cca097a75c1275f8a2d561c9a6cfe4070d8b05ca/dodecagon/verify.py)已使用二次域坐标、有向端点抵消与绕数。这里明确沿用这类数学方法，未将坐标编码和判据本身列为新发现。14 份的放置和原型可用[另写的三角剖分检查](concrete/crosscheck.py)交叉复核。它与 [4454aa 的十边形 8 份核验](https://github.com/4454aa/even-sided-regular-polygons-in-eight/tree/58164fb0e1e9445e7ec496ec8349800b1ea84c4a/decagon)同样使用包含、互斥和面积这一通用判据。

对四份 GitHub 源码归档做了可复现的有限比对。下表给出归档名及固定提交。将链接文件按第一列保存到同一目录，运行 `python3 audit/compare.py 归档目录`。脚本读取归档内的版本记录，在内存中比较，无需解压到工作区。

| 归档名 | 对照项目与版本 | 非空普通文件 | 纳入的连续文本窗口 |
|---|---|---:|---:|
| [dtq.tar.gz](https://codeload.github.com/dtq1997/polygon-dissection/tar.gz/cca097a75c1275f8a2d561c9a6cfe4070d8b05ca) | [dtq1997/polygon-dissection](https://github.com/dtq1997/polygon-dissection/tree/cca097a75c1275f8a2d561c9a6cfe4070d8b05ca) | 205 | 13,106 |
| [4454.tar.gz](https://codeload.github.com/4454aa/even-sided-regular-polygons-in-eight/tar.gz/58164fb0e1e9445e7ec496ec8349800b1ea84c4a) | [4454aa/even-sided-regular-polygons-in-eight](https://github.com/4454aa/even-sided-regular-polygons-in-eight/tree/58164fb0e1e9445e7ec496ec8349800b1ea84c4a) | 24 | 1,043 |
| [kermanx.tar.gz](https://codeload.github.com/kermanx/regular-polygon-dissections/tar.gz/b5f1b1c66081ce1ae2e5576de67c051e032a8951) | [kermanx/regular-polygon-dissections](https://github.com/kermanx/regular-polygon-dissections/tree/b5f1b1c66081ce1ae2e5576de67c051e032a8951) | 172 | 14,799 |
| [kuyanov.tar.gz](https://codeload.github.com/kuyanov/mathpuz-solver/tar.gz/af5fbe3f1d1d77409af27975aac7d7d352e063c1) | [kuyanov/mathpuz-solver](https://github.com/kuyanov/mathpuz-solver/tree/af5fbe3f1d1d77409af27975aac7d7d352e063c1) | 933 | 510 |

[比对程序](audit/compare.py)对研究目录内的非空文件作整文件 SHA-256 比较。对指定源码、Markdown、TeX 和 HTML 等文本，另取连续六个非空行，去掉行内空白后按换行拼接，长度至少 150 字节才比对。对照方共 1,334 个非空文件、29,458 个文本窗口。范围、后缀和阈值都写在脚本中。原始大表、图像和压缩数据只参加整文件比较。整理脚本、首页和审阅日志不在研究目录比对范围内。

**本版存在明确的代码复用。** [比对记录](audit/comparison.txt)显示，与 dtq1997 版本完全相同的两个文件是 `LICENSE` 和 `lean-toolchain`。另命中 1,491 个上游文本窗口，全部对应本地 `heptagon5/formal/Hepta/*.lean`。主要来自 RegThree，另有与 OddFour 和 Palomar 共享的基础定义。窗口相互重叠，一个窗口可能对应多处，不能解释成行数或原创比例。其余三份归档在这两种测试中都没有命中。

核对了命中的模块头与 [NOTICE](heptagon5/formal/NOTICE)，保留了[原许可](heptagon5/formal/LICENSE)和改写说明。例如 `Partner` 使用 `RegThree/Transfer` 的标记点论证，`Kernel` 将 `Mass` 与 `Endpoint` 中的思路推广到五项。复用的几何、定义与源代码均不作为本项目首创。上游三等分工程也没有为本项目的五等分否定结论背书。

这种筛查检不出改写、变量重命名、零散复用、不同坐标系下同构的分割，也不能揭示模型训练资料的来源。文稿按照数学关系注明借鉴，不能用未命中来推断独立创作。

## 四　检索边界与更正

检索了 GitHub 的项目、说明和公开题表，超理论坛讨论，arXiv 与公开网页检索，以及 MathOverflow、Math Stack Exchange、俄文科普和拼块资料。使用的查询组合包括具体边数与份数的中英文和俄文写法、`regular polygon congruent parts disconnected`、`equilateral triangle multiples of 3`、`crook hexiamond regular hexagons`、`rounding Borel flows`、`congruent polygon partition decidability`、`Куянов правильный многоугольник равные части`。复查时又组合查询了 `regular heptagon five congruent disconnected parts`、`equilateral triangle seven pieces orientation preserving`、`正多边形 等分 密度一 可判定性`、`правильный семиугольник пять равных частей`，并按上表边数、份数查找项目说明、论坛与公开论文。逐格可复现的是固定题表比较、初等族筛查和四份源码归档比对。公开搜索会随收录范围和时间变化。

这次没有覆盖所有付费数据库、未索引附件、社交平台、私人通信和同期未发表结果。对附录中的局部排除与计算引理只作了专题级检索。找到更早的例子时，请在 [Issues](https://github.com/yingqi-z20/congruent-polygon-dissections/issues) 给出链接、日期、允许的运动、原型定义及对应命题。明确在先的结果应改列为复现、替代证明或推广。
