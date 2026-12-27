# $n\equiv2\pmod4$ 时的 $3n/2$ 等分

> 研究稿，未经同行评审 · [结果导读](../../RESULTS.md) · [复核范围](../../VERIFICATION.md) · [在先工作](../../PRIOR-ART.md)

这给出[扇区分类](README.md)中一种比例的充分性。份数本身在[公开题表](https://github.com/dtq1997/polygon-dissection/blob/cca097a75c1275f8a2d561c9a6cfe4070d8b05ca/table/table.zh-CN.svg)中已有肯定标记。下面把 [dtq1997 的偶数边 $3n$ 等分构造](https://github.com/dtq1997/polygon-dissection/blob/cca097a75c1275f8a2d561c9a6cfe4070d8b05ca/triple-sides/README.zh-CN.md)里的两种镜像原型合并，仅用平移和旋转铺满。新原型有两个连通块。

写 $n=2d$，其中 $d\ge3$ 为奇数。取 $r=\exp(2\pi\mathrm i/n)$、$m=(1+r)/2$。母图顶点为 $3r^j$。令

```math
 T=\operatorname{conv}(0,1,m),\qquad
 Q=\operatorname{conv}(2,3,3m,2m),\qquad
 P=T\cup\overline T\cup(-Q)\cup(-\overline Q).
```

取下列 $n+d$ 个像

```math
           r^j P\quad(0\le j<n),\qquad
           r^{2j}(P+1)\quad(0\le j<d).
```

$T$ 与其镜像合成一个四边形，$-Q$ 与其镜像合成一个凹六边形。两部分分别在实部非负和实部严格负的半平面内。

任取一个基本扇区。把两条单位半径中下标为偶数的记为 $A$，奇数的记为 $B$，令 $C=(A+B)/2$。沿两条半径以距离 $1,2$ 把扇区分为三层。

* 第一批 $n$ 个像在内层给出三角形 $\operatorname{conv}(0,A,C)$ 和 $\operatorname{conv}(0,B,C)$。在外层给出两个梯形 $Q_U=\operatorname{conv}(2U,3U,3C,2C)$，其中 $U=A,B$。负号相当于半转，故这四块各出现一次。
* 第二批像中，三角形沿偶数号半径向外平移，梯形沿其反向半径向内平移。由于 $d$ 是奇数，反向半径的下标恰为奇数，所以本扇区收到且只收到一个三角形和一个梯形。二者为

```math
       \operatorname{conv}(A,2A,A+C),\qquad
       Q_B-B=\operatorname{conv}(B,2B,A+C,A).
```

两者沿 $[A,A+C]$ 接合，恰铺满中层 $\operatorname{conv}(A,2A,2B,B)$。这里用了 $3C-B=A+C$ 和 $2C-B=A$。每块在平移前后均在相同的基本扇区内，满足模型限制。所有扇区都得到一重覆盖，证毕。
