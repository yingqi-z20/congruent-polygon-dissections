# 素数边正多边形的全等分割猜想

[项目首页](README.md) · [未解题表](未解问题.md) · [五等分专题](five/README.md) · [在先工作](PRIOR-ART.md)

[yingqi-z20](https://github.com/yingqi-z20) 提出以下两条猜想，本仓库于 2026 年 12 月 29 日记录。两条猜想的一般情形均开放。

## 推广猜想

**对任意整数 $k>4$ 和任意素数 $p>k$，正 $p$ 边形都不能分成 $k$ 个全等部分。** 份数 $k$ 可以是合数。用 $S(p)$ 表示正 $p$ 边形可行的全等分割份数的集合。等价地，对每个素数 $p\ge5$ 都有

$$
S(p)\cap\{1,2,\ldots,p-1\}=\{1,2,4\}.
$$

**Conjecture (yingqi-z20).** For every prime $p\ge 5$, the only positive integers $k<p$ for which a regular $p$-gon admits a dissection into $k$ congruent parts are $1,2,4$. Each part is a finite union of closed polygons and may be disconnected or have holes. A single plane isometry moves each part as a whole. Reflections are allowed.

**为什么等价？** 取整个母图得到一份，沿任一对称轴平分得到两份。根据[三等分分类与四等分定理](https://github.com/dtq1997/polygon-dissection/blob/a9b9c12abca36a8688124c58022606ac1e5c1341/README.zh-CN.md#L25-L30)，所有正多边形均可全等四分，能全等三分的边数恰为 $4$ 或 $3$ 的倍数。素数 $p\ge5$ 不在三等分的范围内。因此，尚待证明的恰是排除全部 $5\le k<p$ 的情形。

**为什么要求 $k<p$？** 连接中心与所有顶点就能得到 $p$ 个全等三角形。对 $p=5$，待排除的区间为空。对 $p=7$，它恰好包括五分与六分。[七边形的 Lean 定理](heptagon5/formal/Hepta/DualAll.lean)只解决了五分，**正七边形能否全等六分**是推广后新增的最小问题。

## 原五分猜想

**对每个素数 $p>5$，正 $p$ 边形都不能分成五个全等部分。** 见[首次收录五分猜想的版本](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/fd1469c2ff08a2f87818a9af66350a460bdbe92e/CONJECTURE.md)。取 $k=5$ 即从推广猜想得到此命题。即使五分猜想成立，六分及以上的情形仍须另证。

**Five-part conjecture (yingqi-z20).** For every prime $p>5$, a regular $p$-gon cannot be dissected into five congruent parts.

## 分割的定义

设 $P_p$ 为闭的正 $p$ 边形。原型 $Q$ 是非空有限族有内部的闭凸多边形之并，可以不连通、非凸或有孔。每个平面等距变换 $g_i$ 作用于整个 $Q$，允许反射。各份可以共用边界。称 $P_p$ 可以全等 $k$ 分，是指存在这样的 $Q$ 和 $g_1,\ldots,g_k$，使得

$$
P_p=\bigcup_{i=1}^{k}g_i(Q),\qquad
\operatorname{int}(g_i(Q))\cap\operatorname{int}(g_j(Q))=\varnothing\quad (1\le i<j\le k).
$$

取 $p=7,k=5$ 时，这一定义与[七边形 Lean 工程中的定义](heptagon5/formal/Hepta/Basic.lean)一致。任何一组满足上式且 $4<k<p$、$p$ 为素数的实例，都能推翻推广猜想。

## 与已有公开问题的关系

| 公开问题 | 与两条猜想的关系 |
|---|---|
| [dtq1997 的可分配对分类问题](https://github.com/dtq1997/polygon-dissection/blob/a9b9c12abca36a8688124c58022606ac1e5c1341/site/data/open_problems.json#L4-L10) | 要求确定所有可分的 $(n,k)$。推广猜想预言其中 $n$ 为素数且 $1\le k<n$ 的完整答案。 |
| [同页的不互素猜想](https://github.com/dtq1997/polygon-dissection/blob/a9b9c12abca36a8688124c58022606ac1e5c1341/site/data/open_problems.json#L6-L9) | 它问 $\gcd(n,k)>1$ 是否足以保证可分。这里恒有 $\gcd(p,k)=1$，所以即使不互素猜想成立，也不能据此判断这些题目。 |
| [五、六、七等分的分类问题](https://github.com/dtq1997/polygon-dissection/blob/a9b9c12abca36a8688124c58022606ac1e5c1341/site/data/open_problems.json#L120-L128) | 这一问题与推广猜想在 $k=5,6,7$、$p>k$ 时相交。该页另问大于三且不被五整除的奇数边数中有无五分正例。若回答为无，即推出原五分猜想。这个回答没有涉及 $k>5$，推广猜想也没有涉及合数边数，如 $n=9$。 |
| [正七边形六等分](https://github.com/dtq1997/polygon-dissection/blob/a9b9c12abca36a8688124c58022606ac1e5c1341/site/data/open_problems.json#L347-L354) | 这一题已有独立提问。推广猜想对它给出否定预测，原五分猜想没有涵盖它。 |

[超理论坛原帖](https://chaoli.club/index.php/12478/0)给出同一分割模型及三、四等分结果。[检索说明](PRIOR-ART.md)记录了对相关提问的核查范围。署名记录谁向本项目提出了猜想，不主张最早提出。

## 目前的证据

本项目的[保向障碍定理稿](oddsmall/orientation.zh.md)指出，对素数 $p\ge5$ 和 $2\le k<p$，若存在全等分割，就必须用到反射。仅凭这一限制无法排除全等分割，已知可行的四分本身也需要反射。

在[本版题表](题表.csv)中，$p\le30$ 且 $4<k<p$ 的素数边题目共 84 格。其中 1 格有 Lean 反证，3 格有计算机辅助反证稿，另 80 格在项目内仍列为未解。已有反证或反证稿的四格都属于五分。提出猜想没有改变任何一格的证明状态。

### 五等分的已有进展

| 素数 | 五等分证据 |
|---|---|
| $7$ | [Lean 总定理](heptagon5/formal/Hepta/DualAll.lean)证明 `¬ Hepta.Five 7`，允许反射 |
| $11,13$ | [定理 40](five/十一边形.md)、[定理 41](five/十三边形.md)给出计算机辅助的反证稿，仍待独立审阅 |
| $17$ | [反证稿](five/十七边形.md)通过[项目内独立复核](five/seventeen/独立复核.md)，仍待外部审阅 |
| $19$ | [反证初稿](five/十九边形.md)报告各支无未决，尚待独立复核。本题仍列待解 |
| $23,29$ | [二十三边形](five/二十三边形.md)和[二十九边形](five/二十九边形.md)均有各分支汇合的计算机辅助反证初稿。[混合型末轮重放](VERIFICATION.md)无未决，仍待独立审查，保留未解分类 |
| 其余素数 $p>5$ | [统一论证](five/prime/README.md)排除部分分支，未获一般结论 |

[旋转伙伴统一排除稿](five/prime/rotation/README.md)覆盖所有素数 $p\ge11$。对 $p\ge23$，[共同实中心的保向非等差型](five/prime/direct/全角域.md)另有排除稿。这里的保向只指去掉反射伙伴后的三份。混合非等差型仍开放。对 $k=6$，[七边形的必要条件](heptagon6/README.md)把有限相对旋转群的阶限制到 7 的倍数。

对于 $p\ge11$ 的素数，$\gcd(p,30)=1$，$7\nmid p$，且 $2\varphi(p)-p=p-2\ge9$。因此[定理 P](five/旋转伙伴.md)的数值前提成立。按[对称伙伴必要条件](oddsmall/orientation.zh.md)和该稿的推理，若有五等分，就有两份被母图的某个反射互换。[定理 30](oddsmall/prime.zh.md)进一步限制其余三份的放置。要证明五分猜想，仍须排除所有含反射伙伴的放置。十一、十三、十七边形的角带和顶点集合依赖具体的 $p$，有限次枚举无法直接推广至任意素数。
