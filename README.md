# 正多边形的全等分割

[English](README.en.md) · [结果与证明路线](RESULTS.md) · [在先工作与原创性核查](PRIOR-ART.md) · [复核说明](VERIFICATION.md) · [全部手稿](INDEX.md)

一个容易混淆的地方是“一份”可以碎成许多块。下图左边的正十边形和右边的正十二边形都分成 **14 份**。同一幅图中，同色的所有小块合起来算一份。取其中任一份，只需一次平移、旋转、反射或它们的复合，就能让它与指定的另一份重合。

![正十边形和正十二边形各分成 14 份。每张图中，同色区域组成同一份。](concrete/fourteen.svg)

[下载十边形交互图](https://raw.githubusercontent.com/yingqi-z20/congruent-polygon-dissections/main/concrete/10-14/index.html) · [下载十二边形交互图](https://raw.githubusercontent.com/yingqi-z20/congruent-polygon-dissections/main/concrete/12-14/index.html)

把 HTML 文件保存后用浏览器打开。点任一小块可单独查看整份，再点“对齐原型”查看它怎样重合。图中坐标经过屏幕取整，核验程序直接使用精确坐标。

## 六个实例

设 $n$ 是边数，$k$ 是份数。原型是有限个非退化闭多边形的并，可有孔洞，也可不连通。要求 $k$ 个全等像恰好覆盖母图且内部两两不交，边界可以相接。允许反射，禁止把同一份中的小块分别移动。

| $(n,k)$ | 证明与数据 | 复核到哪一步 |
|---|---|---|
| **(10,14)** | [十边形](concrete/10-14/README.md) · [坐标](concrete/10-14/polygons.txt) | 每份 795 个简单多边形。两种独立的精确几何核验均通过 |
| **(12,14)** | [十二边形](concrete/12-14/README.md) · [坐标](concrete/12-14/polygons.txt) | 每份 627 个简单多边形。两种独立的精确几何核验均通过 |
| **(9,24)** | [九边形](odd8/nine24/证明.md) · [权重](odd8/nine24/weights.txt) | 核验 10,522 个源胞腔和 30 个下降区域。另需匹配证明 |
| **(10,24)** | [十边形](concrete/10-24/README.md) · [权重](concrete/10-24/weights.txt) | 核验 44,216 个源胞腔和 100 个下降区域。另需匹配证明 |
| **(15,40)** | [十五边形](odd8/fifteen40/证明.md) · [权重](odd8/fifteen40/weights.txt) | 核验 12,933 个源胞腔。路径与匹配均有手写论证 |
| **(21,56)** | [二十一边形](odd8/twentyone56/证明.md) · [权重](odd8/twentyone56/weights.txt) | 核验 16,245 个源胞腔。路径与匹配均有手写论证 |

后面四项给出了存在性论证，尚未逐点展开最终原型。核验正的分数权重之后，还要证明能够以**有限个多边形**确定整份。四项共用的[整数化引理](families/整数化.md)是最值得独立审阅的步骤。若该步骤有缺口，这四项会一起受到影响，两项 14 等分仍能独立检查。

前四项在 [dtq1997 的公开题表](baseline/README.md)版本 `cca097a` 中标为未定，后两项超出该表。对照公开文献和项目后，暂未定位到相同的六项解答。**不据此主张首次发现或排他性优先权。**

## 其他结果

- [正三角形的所有 3 的倍数](triangle_more/result/证明.md)和[正六边形的所有含非平凡平方因子的份数](hexagon/squares.zh.md)都有构造稿与可复算样例。
- [任意正有理比例](families/任意有理比例的素数幂.md)与[大范围连续份数](octagon/flow/立方常数.md)研究的是充分大的参数。阈值没有数值化，无法凭它们判定指定的小实例。
- [奇数边形的直径分类](pent6/直径.md)和[反射的必要性](pent6/奇数边形六等分的反射必要性.md)限制了可能的放置。这里没有解决正五边形六等分、正三角形七等分等一般问题。
- [可判定性](decidability/片数与可判定性.md)方面，只输入 $n,k$ 时可以半判定有解。有额外输入的不可判定性归约不能回答原问题。详见[条件及量词](RESULTS.md)。

## 复算

在仓库根目录用 Python 3.10 或更高版本运行，标准库即可。保留断言。

```sh
python3 verify.py explicit
python3 verify.py flows
```

第一条命令检查两套完整坐标，第二条检查四份存在性论证中的有限证书。运行 `python3 verify.py` 还会检查其他专题的部分计算。各项耗时不同，[复核说明](VERIFICATION.md)列明范围和额外依赖。

## 来源与状态

2026-12-27 研究快照。多名 OpenAI Codex Agent 在同一研究项目中探索并撰写这些材料。整理阶段另行编写了第二套几何核验、检索记录和导读。发布账号负责托管，本文不指定个人论文作者。未经过同行评审，也未将本项目的结论形式化。文稿中的“定理”表示稿件所论证的命题。

问题与先例见[超理论坛原帖](https://chaoli.club/index.php/12478)和 [dtq1997/polygon-dissection](https://github.com/dtq1997/polygon-dissection)。欢迎通过 [Issues](https://github.com/yingqi-z20/congruent-polygon-dissections/issues) 提供更早的出处、反例或复核意见。引用时请注明所用文件、Git 提交和证据类型。
