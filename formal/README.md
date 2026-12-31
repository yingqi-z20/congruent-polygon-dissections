# 正多边形全等分割的 Lean 证明

[全部定理](Poly.lean) · [原几何模型的验算](GoalCheck.lean) · [公理审计](Audit.lean) · [核验记录与复现](核验记录.md) · [外部结论对照](外部结论.md)

本批以已有证明为范围，整理为 Lean 4.37.1 工程。最值得先看的三个入口是[保留直径的充要条件](直径必要性.md)、[奇数边形六等分的反射必要性](反射必要性.md)和[正多边形全等折带分类](等宽折带.md)。后两项各用了比原稿枚举更小的代数核验。

**独立增补。** [每份最少要几片三角形](TrianglePieces/README.md)给出一般下界及 $k\mid 2n$ 时的最小值。另运行 `bash TrianglePieces/verify.sh`。本模块不在 `import Poly` 的导入闭包内。

## 几何模型

* [Poly.Cuts](Poly/Euclidean.lean) 直接使用原七边形工程的 [Plane、Polygonal 和 polygon](../heptagon5/formal/Hepta/Basic.lean)。母图是单位圆上 $n$ 个等距顶点的闭凸包。原型是非空有限列的闭凸多边形之并，每个多边形内部非空。允许不连通和孔洞。
* 每份为原型在一个整体等距变换下的像，允许反射。各份的并恰好等于母图，内部两两不交，边界可以共用。[Admits](Poly/Euclidean.lean) 表示存在这样的分割，$k=5$ 时与 `Hepta.Five` 一致。
* [Dissection 和 Splits](Poly/Basic.lean) 在复平面中记录同一问题。对 $n>0$，`splits_iff_admits` 给出双向转换。[相似变换](Poly/Scaling.lean)允许构造时选不同的尺度和初始方向。另有限制的命题在下表中单独列出。

## 一般分割中的结论

| 问题 | 结论 | Lean 入口 |
|---|---|---|
| [直径](直径必要性.md) | 对 $n\ge3$，存在保留直径的 $k$ 等分当且仅当 $k\mid2n$。充分方向可使每份都含全部顶点 | [retains_iff_dvd](Poly/Classification.lean)、[full_corners_iff](Poly/Touch.lean) |
| [公共像点和顶点](公共点与顶点.md) | $k\ge3$ 时公共像点只能是母图中心，$k=2$ 时精确条件是位于镜轴上。另有顶点伙伴、半转与五份覆盖的限制 | [common_iff](Poly/Center.lean)、[vertex_partner](Poly/CommonPartner.lean) |
| [六等分必须用反射](反射必要性.md) | $n\ge5$ 为奇数且 $3\nmid n$ 时，六等分必须同时使用保向和反向放置，原型无反向对称 | [six_both_placements](Poly/DirectSix.lean)、[两个秩估计](六等分的秩估计.md)、[双线性证书](六十阶双线性证书.md) |
| [对称性](外框对称像.md) | $n\ge5$ 时原型的旋转对称阶 $m\le n$。若 $3\le k<6n+2$ 则 $m<n$。另有外框对称像组数的下界 | [rotation](Poly/Rotation.lean)、[OrbitGroups](Poly/OrbitGroups.lean) |
| [面积整性](面积整性.md) | 有限角度群下的参数环与整除条件，包含二面体方向的专门结论 | [Area](Poly/Area.lean) |
| [平移类数下界](平移类下界.md) | 各类次数有公共素因子时至少有 $\varphi(n)$ 类，$n$ 为 2 的幂时下界减一。两份以上只用同一原型的平移像，当且仅当母图是正方形 | [欧氏平面定理](Poly/TranslationClasses.lean)、[有限群推广](Poly/TranslationGroups.lean)、[纯平移分类](Poly/Translation.lean) |

## 直接给出全等分割的构造

| 母图 | 已证可行的正整数份数 | Lean 入口 |
|---|---|---|
| [正三角形](构造与坐标.md) | $3\mid k$，并且每份可以用同样多的全等三角室组成 | [triangle_admits](Poly/Triangle.lean)、[triangle_chambers](Poly/TriangleCount.lean) |
| [正三角形的小份数](小三角形等分.md) | $5h^2,10h^2,15h^2,30h^2$，$h\ge1$ | [triangle_small_admits](Poly/SmallTriangle.lean) |
| [正六边形](构造与坐标.md) | $k<11$、$\gcd(k,6)\ne1$、含非平凡平方因子，满足其中一项即可 | [hexagon_admits](Poly/Hexagon.lean) |
| [正十边形和正十二边形](构造与坐标.md) | 各 14 份，每份分别用 1039 和 1020 个闭三角形 | [两个精确坐标证明](Poly/Coordinates.lean) |
| [正偶数边形](棋盘与有符号分割.md) | $n=2d\ge4$，$d\mid k$，或 $3k=5n$。正方形可取所有正份数 | [even_half_multiple、square_splits](Poly/HexStripPaired.lean)、[even_ratios_admits](Poly/Families.lean) |
| 任意正 $n$ 边形，$n\ge3$ | $k\mid 2n$ | [splits_of_dvd](Poly/Touch.lean) |

各行可合并使用。另有外部已证的三等分完整判据、四等分和 $k\mid 4n$ 等结果，见[外部结论对照](外部结论.md)。它们不计入本工程独立构造的范围。

## 有额外限制的分类和排除

* [等宽折带](等宽折带.md)给出全部 $N\ge3$ 的[充要条件](Poly/HexStripClassification.lean)，包括正八边形恰为 8 的正倍数份。正六边形还分别处理了[平行四边形原型](平行四边形.md)和[指定的六格拼块](固定六格拼块.md)。
* [平移扇区与奇数边形半幅](扇区与半幅.md)包括提升判据和[比例分类](Poly/SectorRatios.lean)。偶数 $n\ge4$ 且 $n<k<2n$ 时，平移扇区模型仅有 $k/n=3/2,5/3$ 两种可能，两者均可构造。见[有限核验](扇区平移模型有限核验.md)。该限制下排除十边形十六等分，与允许更一般放置的构造相容。
* [三角形轴向限制](三角形轴向限制.md)和[七等分的两个居中分支](三角形七等分的居中分支.md)各有独立的几何假设。一般正三角形七等分、一般正六边形十一和十三等分、允许反射的正五边形六等分均没有在此判定。

## 有符号整数流

[有符号分割](棋盘与有符号分割.md)的[最终定理](Poly/SignedFlowComplete.lean)对互素正整数 $p,q$、$R=\sqrt{1+p/q}<3$ 和任意给定的中点近似精度，构造步长、统一有界短路径、合法整数流和分片数界。路径存在性已在工程内证明。流量允许为负，不能从这个定理直接推出全等分割。环面流的后续正流估计与整数化不在本批范围内。

## 复核

保留 `formal/` 与 `heptagon5/formal/` 的相对位置。使用 Elan 和 Python 3.10 以上版本，从项目根目录运行以下命令。已有依赖缓存时可省略第二行。

~~~sh
cd formal
lake exe cache get
python3 -B tools/verify.py --examples --fresh
~~~

只需 Lean 证明时，也可以直接在本目录运行 `lake build` 和 `lake env lean Audit.lean`。导入全部证明只需一行。

~~~lean
import Poly
#check Poly.retains_iff_dvd
#check Poly.Dissection.six_both_placements
#check Poly.polygon_strip_iff
#check Poly.Signed.signed_flow_complete
~~~

[核验记录](核验记录.md)区分从源码构建、声明公理审计、独立内核重放以及外部兼容性检查。来源和改编说明见 [NOTICE](NOTICE)。原七边形五等分证明中，本批只使用 35 个通用模块。
