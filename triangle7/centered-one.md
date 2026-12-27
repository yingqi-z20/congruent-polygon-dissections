# 居中三份之外的四份不能共用一个偏移量

> 研究稿，未经同行评审 · [结果导读](../RESULTS.md) · [复核范围](../VERIFICATION.md) · [在先工作](../PRIOR-ART.md)

**定理。** 记 $\omega=e^{2\pi\mathrm i/3},\ s=\omega^2$，正三角形 $T$ 的三个顶点为 $1,\omega,s$。设 $P$ 为有限个闭多边形的并且含顶点 1。七份
```math
            P,\quad \omega P,\quad sP,\qquad
                 q(P+d)\quad(q\in Q)
```
不能构成 $T$ 的全等分割。这里 $Q$ 为四个单位根组成的集合，要求 $\sum_{q\in Q} q\ne0$，各份只需内部两两不交。

由[实际朝向消失和排除](actual.md)，和为零也不可能，因为四个单位根和为零必能分成两个相反对。因此本结论处理了[保向剩余分支](projected.md)第一种情形中的 $d=e$。

以下所有角度数值以度为单位。用正三角形的外接圆半径作长度单位。

## 1. 角点迫使三重对称的局部形状

写 $W=P+d$，$B=\bigcup_{q\in Q}qW$。则 $B$ 关于原点三重旋转对称，因为前三份的并有此对称性，且 $B$ 是其在 $T$ 内部的余部的闭包。取 $m$ 为 3 及各 $q$ 的阶的公倍数，记 $G=\mu_m$。在不落在各相关边界的点 $x$ 取
```math
                         S_x=\{g\in G:gx\in W\}.
```
从此所谓一般点只须避开有限条线段。它们的集合在每个开集内稠密，可使同一 $G$ 轨道上的点同时一般。因四份内部不交，$QS_x$ 为无重复的乘积，且关于乘 $\omega$ 不变，故
```math
                    3\mid |S_x|,\qquad \sum_{g\in S_x}g=0.       \tag{1}
```
第二式用了 $\sum q\ne0$。此外，$B$ 的形心在原点，故 $W$ 的形心也在原点。

四份中的任何一份都不含 $T$ 的顶点。否则 $W$ 含模为 1 的点，四个旋转像必须是大三角形顶点，但只有三个。又因 $W\subseteq\bigcap_{q\in Q}q^{-1}T$，它的直径小于 $T$ 边长。事实上，达到边长必须在每个 $q^{-1}T$ 中都取到两个顶点。因此 $P$ 在 1 的充分小邻域内填满整个顶角。

记 $x_0=1+d$，它不为零，因为 $W$ 有内部，形心不可能等于支撑顶点。取 $W$ 内部的一般点趋于 $x_0$，选子列使 $S_x=S$ 不变。于是 $1\in S$，且 $Sx_0\subset W\subset T+d$。除去 1 后，$S$ 的其余点在单位圆上一段长度至多 $120^\circ$ 的弧上。这是因为从 $x_0$ 看其余各点，方向均在 $60^\circ$ 的顶角内，圆周角定理给出两倍的弧长上界。各点在该弧中点方向的投影至少是 $1/2$，而它们之和为 $-1$。由式 (1) 只有 $S=\{1,\omega,s\}$ 可行。

因此顶点为 $x_0,\omega x_0,sx_0$ 的正三角形位于 $T+d$ 内并共用顶角。两条相邻边必同向，故 $x_0=\lambda>0$ 为实数。令 $\delta=1-\lambda$，则
```math
             W=P-\delta,\qquad 0<\lambda<1,\qquad
             \lambda T\subseteq\operatorname{conv} W .
```
小于 1 由四份不能含大顶点得出。于是每个 $y\in W$ 都满足
```math
             \operatorname{Re} y+\sqrt3 |\operatorname{Im}y|
                              \le\lambda .                       \tag{2}
```
还有 $|y|\le\lambda$。否则由式 (2) 所有同模长的允许方向都在以负实轴为中心、长度小于 $120^\circ$ 的弧上，与式 (1) 矛盾。这里可先取一般内点再取闭包。

## 2. 两个必被覆盖的扇区

把 $Q$ 的四个辐角都按 $120^\circ$ 约化。取圆周上最近的两项 $q_1,q_2$，角距写为 $2\beta$，于是 $0\le\beta\le15^\circ$。允许角距为零。存在略大于 $\beta$ 的 $\psi$，使
```math
     r=\frac{\lambda}{2\cos(60^\circ-\psi)},\qquad
               r\cos\beta+\delta>\lambda .                     \tag{3}
```
可令 $\psi$ 任意接近 $\beta$。为证明，只需在 $\psi=\beta$ 证明严格不等式。当 $\beta=0$ 时显然。否则，由 $\lambda qT\subset T$，若 $\lambda>1/2$，这四个辐角都能取在 $[-\theta,\theta]$，其中 $\theta=60^\circ-\arccos(1/(2\lambda))$。四项间距至少 $2\beta$，故 $\theta\ge3\beta$。当 $\lambda\le1/2$ 时以下第一步不等式也成立。于是
```math
 \frac{\delta}{\lambda}\ge 2\cos(60^\circ-3\beta)-1
       \ge \frac{3\beta}{60^\circ}
       > \sqrt3\tan\beta
       >\frac{\sqrt3\tan\beta}{1+\sqrt3\tan\beta}.
```
中间两步分别用余弦在 $[0,60^\circ]$ 的凹性和正切在 $[0,15^\circ]$ 的凸性，以及 $\sqrt3\tan15^\circ=2\sqrt3-3<3/4$。这正给出 式 (3)。

取 $z_\pm=r e^{\pm\mathrm i\beta}$，辐角仍按度理解。它们都在 $\lambda T$ 内部，故 $z_\pm+\delta$ 在 $T$ 内部。由式 (3)，这两个点的模都大于 $\lambda$，所以不在 $B$ 内。而它们与 $\omega\delta,s\delta$ 的距离更大，因为辐角绝对值不超过 $15^\circ$。所以也不属于 $\omega P,sP$。故 $z_+,z_-$ 的充分小邻域都在 $W$ 内。

下面证明这两个邻域缩小后，它们各自的三重旋转像也都在 $W$ 内。这样一来，$q_1W$ 和 $q_2W$ 内部相交，因为可各将其中一个点先乘 $\omega$ 的合适幂，再乘相应 $q_i$，使二者重合。这便给出矛盾。

## 3. 一般角度下的旋转约束

对 $z_\pm$ 的小邻域内的一般点 $x$，令
```math
             \alpha=60^\circ-\arccos\frac{\lambda}{2|x|}.
```
它可以任意接近 $\psi$。由式 (2)，同模长的点在辐角 $(\alpha,120^\circ-\alpha)$ 与 $(-120^\circ+\alpha,-\alpha)$ 上都不可能在 $W$ 中。因而
```math
                   D(y)=1_W(y)-1_W(\omega y)
```
在第二段弧上为零。又因 $B$ 三重旋转对称，$\sum_{q\in Q}D(q^{-1}y)=0$。将 $D$ 限制在 $xG$ 上作离散傅里叶展开，其频率只能属于
```math
      Z=\{j\bmod m: 3\nmid j,\ \sum_{q\in Q} q^j=0\}.
```
若
```math
                    120^\circ-2\beta>360^\circ |Z|/m,            \tag{4}
```
则取 $\psi$ 足够接近 $\beta$，邻域足够小，便有 $120^\circ-2\alpha>360^\circ |Z|/m$。上述零弧含至少 $|Z|$ 个连续轨道点。范德蒙德行列式非零，故 $D$ 在整个轨道上为零。这给出所需的旋转像。

下面证明式 (4)。若四个单位根之和为零，则必能分成两个相反对。对 $Q$ 的三种配对分别考虑两对的比值 $u,v$，记 $N$ 为二者阶的最小公倍数。若 $u^j=v^j=-1$ 有解，则两个阶所含 2 的幂次相同且为正，全部解为 $j\equiv N/2\pmod N$。只计 $3\nmid j$，故 $3\nmid N$。又因 $\sum q\ne0$，排除 $N=2$。每个有关 $N$ 恰好贡献 $2m/(3N)$ 个频率，同一 $N$ 只须计一次。

若没有 $N=4$，则三个最小的可能值为 $8,10,14$，故
```math
                      |Z|/m\le(1/8+1/10+1/14)\cdot 2/3<1/4 .
```
若有 $N=4$，两个比值均为 $\pm\mathrm i$，可写 $Q=q\{1,\mathrm i,u,\mathrm i u\}$。于是
```math
                  \sum_{a\in Q} a^j=q^j(1+\mathrm i^j)(1+u^j).
```
第一个括号贡献 $2m/(3\cdot4)$ 个频率。第二个括号若有贡献，$u$ 的阶 $n$ 为偶数且不被 3 整除。因 $\sum q\ne0$ 排除 $n=2$，因四项互异排除 $n=4$。故 $|Z|/m\le(1/4+1/8)\cdot 2/3=1/4$。若取等必须 $n=8$。此时 $u$ 的辐角是 $45^\circ$ 的奇数倍，四项的辐角约化后最小间距为 $15^\circ$，故 $2\beta=15^\circ$。

综上，因 $2\beta\le30^\circ$，式 (4) 总成立。两个邻域内的一般点 $x$ 都满足 $1_W(x)=1_W(\omega x)=1_W(sx)=1$。由闭性可取整个小邻域。这就完成了第 2 节的重叠矛盾，定理得证。
