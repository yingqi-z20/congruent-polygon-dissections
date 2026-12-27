# 居中三份之外的两对不能含半转对

> 研究稿，未经同行评审 · [结果导读](../RESULTS.md) · [复核范围](../VERIFICATION.md) · [在先工作](../PRIOR-ART.md)

沿用[居中分支](paired.md)的记号。这里给出一个不依赖有限计算且不限制群阶的几何结论。

**定理。** 设 $d\ne e,\ w\ne-1$，朝向均为单位根。七份
```math
 P,\quad\omega P,\quad\omega^2P,\quad
 a(P+d),\quad -a(P+d),\quad b(P+e),\quad bw(P+e)
```
不能分割顶点为 $1,\omega,\omega^2$ 的闭正三角形 $T$。要求 $1\in P$，其余假设同 [paired.md](paired.md)。

## 1. 半转对占据最外层

写 $W_d=P+d,\ W_e=P+e,\ M_j=\max_{x\in W_j}|x|$，这里 $j=d,e$。记四个不居中放置的并为 $B$。它是 $T$ 内去掉前三份后余部的闭包，因此关于原点三重旋转对称。对含所有朝向及 $-1$ 的有限旋转群 $G$，令
```math
 S_j(x)=\{g\in G: gx\in W_j\}\qquad (j=d,e).
```
取一般点 $x$，即避开所有相关边界的有限条线段，使同一轨道上的点都在每一份的内部或外部。对 $Gx$ 中属于 $B$ 的点求和，由三重对称和内部不交得
```math
                    b(1+w)\sum_{g\in S_e(x)}gx=0 .
```
所以只要 $x\in W_e$，对 $g\in S_e(x)$ 平均 $|gx+d-e|^2$，就有 $M_d^2\ge |x|^2+|d-e|^2$。取一般点趋于最大模长处得到
```math
                   M_e<M_d\le1/\sqrt3.                            \tag{1}
```
右侧不等式因为 $aW_d\subseteq T\cap(-T)$，该正六边形的顶点辐角为 $30^\circ$ 加 $60^\circ$ 的整数倍，顶点模长均为 $1/\sqrt3$。

附带指出，若把半转 $-1$ 换成另一个 $v\ne-1$，原和式左边还要加上 $a(1+v)\sum_{g\in S_d(x)}gx$。此时必有 $M_d=M_e$，否则对较大者的最外层一般轨道，仍得相同的零和及平移后模长平方平均值增加，与另一模长较小矛盾。

## 2. 最大模长的方向

置 $M=M_d,\ z=1+d$。由 $W_d\subseteq T+d$，有
```math
              \Re(y-z)+\sqrt3|\Im(y-z)|\le0
                            \quad (y\in W_d).                      \tag{2}
```
在 $|x|>M_e$ 的区域，$B$ 只有半转对的两份。于是对任一模长为 $M$ 的 $x\in W_d$，在每一对 $\{\omega x,-\omega x\},\{\omega^2 x,-\omega^2 x\}$ 中，至少有一个点属于 $W_d$。这三个点是同一正六边形的顶点，每对反点恰取一个。它们都在同一个开半圆内，因为任一模长为 $M$ 的 $y\in W_d$ 有 $|y+e-d|\le M_e<M$，即 $\Re(y\overline{d-e})>0$。因此它们只能为六边形上连续的三个顶点。

必有 $|z|=M$。若 $|z|<M$，在式 (2) 的 $60^\circ$ 角域内，圆 $|y|=M$ 上允许的部分包含在一段小于 $120^\circ$ 的弧内。可直接写成
```math
              \Re(y e^{\pm60^\circ\mathrm i})
                            \le\Re(z e^{\pm60^\circ\mathrm i}).
```
等价的几何论证是取角域两边射线从 $z$ 出发交圆的两个点，由圆内交弦角定理，所截前方弧和后方弧的长度之和为 $120^\circ$，后方弧的长度严格为正。此与有三个连续顶点矛盾。

另一方面，$P$ 的直径至多 $2M\le2/\sqrt3$。大三角形内部满足
```math
                       \Re x>1/2,\qquad |x|>1/\sqrt3             \tag{3}
```
的点都在 $P$ 内部。事实上，这些点在 $B$ 外，且由 $|\Im x|<1/(2\sqrt3)$ 知它们到 $\omega,\omega^2$ 的距离均大于 $2/\sqrt3$。取闭包得 $1/2\pm\mathrm i/(2\sqrt3)\in P$。由
```math
              |z-1/2\pm\mathrm i/(2\sqrt3)|\le M=|z|
```
推出
```math
           \Re z\ge1/3+|\Im z|/\sqrt3,\qquad |\arg z|\le30^\circ. \tag{4}
```
角度界由 $M\le1/\sqrt3$ 得出，等号只可能在 $M=1/\sqrt3$ 成立。

取 $x=z$，三个连续顶点中至少一个是 $e^{\pm60^\circ\mathrm i}z$。由式 (2)，这要求 $|\arg z|\ge30^\circ$，因为向量 $(e^{\pm60^\circ\mathrm i}-1)z$ 的辐角是 $\arg z\pm120^\circ$，需落在 $[150^\circ,210^\circ]$ 内。取共轭后只剩
```math
                    z=1/2+\mathrm i/(2\sqrt3).
```
又 $az$ 必为 $T\cap(-T)$ 的顶点，故 $a\in\mu_6$。交换半转对中的两份，可取 $a\in\mu_3$。把 $B$ 中四份一起乘以 $a^{-1}$，并没有改变它们的并，因而可设 $a=1$。

## 3. 原点附近的重叠

此时 $d=z-1=\omega z$。在 $z$ 的充分小邻域中，$W_d$ 填满辐角在 $150^\circ,210^\circ$ 之间的整个内角，因为式 (3) 在顶点 1 的充分小内邻域成立。又 $-\omega z\notin W_d$，因为 $-\omega z-z=-\mathrm i/\sqrt3$ 违反式 (2)。由 $B$ 的三重对称、式 (1) 和闭性，邻域取得充分小时，每个从 $z$ 出发的上述内角点 $x$ 均满足 $\omega x\in W_d$。故 $\omega x-d=\omega(x-z)\in P$，从而 $\omega P$ 在原点附近填满辐角 $30^\circ$ 至 $90^\circ$ 的内角。

可是 $-d=1/2-\mathrm i/(2\sqrt3)$。取辐角在 $30^\circ$ 和 $60^\circ$ 之间、模长充分小的点 $u$。则 $-d+u$ 在 $T$ 内部且满足式 (3)，因为它从下边界向内，并向远离原点的一侧移动，实部也增加。故 $u$ 在 $W_d$ 内部。这与 $\omega P$ 内部不交矛盾，定理得证。
