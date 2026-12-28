# 素数边正多边形的全等五分猜想

[项目首页](README.md) · [五等分专题](five/README.md) · [未解题表](未解问题.md) · [在先工作](PRIOR-ART.md)

**猜想（[yingqi-z20](https://github.com/yingqi-z20) 提出，本仓库于 2026 年 12 月 29 日记录）。** 对每个素数 $p>5$，正 $p$ 边形都不能分成五个全等部分。

**Conjecture (yingqi-z20).** For every prime $p>5$, a regular $p$-gon cannot be dissected into five congruent parts. Each part may be a disconnected finite union of closed polygons with holes. A single isometry moves each copy as a whole, and reflections are allowed. The conjecture is open in general.

## 这里的五分允许什么

设 $P_p$ 为闭的正 $p$ 边形。原型 $Q$ 是非空有限族有内部的闭凸多边形之并，可以不连通、非凸或有孔。每份由一个平面等距变换 $g_i$ 作用于整个 $Q$ 得到，允许反射。允许各份共用边界。猜想断言，不存在满足下列两式的 $Q,g_1,\ldots,g_5$。

$$
P_p=\bigcup_{i=1}^{5}g_i(Q),\qquad
\operatorname{int}(g_i(Q))\cap\operatorname{int}(g_j(Q))=\varnothing\quad (1\le i<j\le5).
$$

这与[七边形的形式化定义](heptagon5/formal/Hepta/Basic.lean)使用同一模型。把 $p=5$ 排除很重要。正五边形的中心与五个顶点相连就给出了五个全等三角形。

## 特例及一般情形

| 素数 | 本次公开的证据 |
|---|---|
| $7$ | [Lean 总定理](heptagon5/formal/Hepta/DualAll.lean)证明 `¬ Hepta.Five 7`，允许反射 |
| $11,13$ | [定理 40](five/十一边形.md)、[定理 41](five/十三边形.md)给出计算机辅助的反证稿，仍待独立审阅 |
| $17,19,23,29$ | [定理 P 的有限加强](five/旋转伙伴.md)排除由母图旋转互相联系的两份。$17,19$ 另有[三阶分组排除](five/h3/证明.md)。四题都仍开放 |
| 其余素数 $p>5$ | 只有一般限制，未得到全分支排除 |

对于 $p\ge11$ 的素数，$\gcd(p,30)=1$，$7\nmid p$，且 $2\varphi(p)-p=p-2\ge9$。因此[定理 P](five/旋转伙伴.md)的数值前提成立。按[对称伙伴必要条件](oddsmall/orientation.zh.md)和该稿的推理，若有分割，就有两份被母图的某个反射互换。[定理 30](oddsmall/prime.zh.md)进一步限制其余三份的放置。**证明猜想还需要排除所有含反射伙伴的放置。** 十一、十三边形的角带和顶点集合依赖具体的 $p$，有限次枚举无法直接推广至任意素数。反过来，任一满足上述条件的具体分割就足以推翻猜想。

## 与已有公开问题的关系

dtq1997 的[小份数分类问题](https://github.com/dtq1997/polygon-dissection/blob/90d3b09226c2cd14642e6bd63b04531fb8e2acf4/site/data/open_problems.json#L122-L128)已问过，是否存在大于三、且不被五整除的奇数边数能实现全等五分。若这个更广问题的答案为否，就推出本猜想。本猜想对合数边数（例如 $9$）没有断言。这里记录项目提出者对素数子族的明确猜测，不主张最早提出，也不改变题表中任何一格的证明状态。
