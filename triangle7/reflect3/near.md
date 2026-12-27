# 两个同朝向放置，配对反射轴邻近所选顶角的中线

> 研究稿，未经同行评审 · [结果导读](../../RESULTS.md) · [复核范围](../../VERIFICATION.md) · [在先工作](../../PRIOR-ART.md)

沿用[三重旋转的归约](rank.md)。以母图外接圆半径为单位，大顶点为 $1,\omega,\omega^2$，写 $\omega=e^{2\pi\mathrm i/3}$。设原型 $P$ 含 1，另外六份为
```math
             \omega P,\quad\omega^2 P,\quad
             P+d,\quad P+e,\quad S(P+d),\quad S(P+e),
```
其中 $d\ne e$，$S$ 是过大中心的反射，后四份合成 $B$。$B$ 关于原点三重旋转对称，且 $SB=B$。

**定理。** 若 $S$ 的轴与经过 1 的中线之间的锐角小于 $30^\circ$，则不可能这样分割。

轴与中线重合时已由[正置六阶群](../d3.md)排除。以下取共轭后可设 $S z=e^{\mathrm i\theta}\bar z,\ 0<\theta<60^\circ$。本篇不依赖计算机枚举。

## 1. 反射和两个强制覆盖区域

以 $x=(x_0,x_1,x_2)$ 为重心坐标，点的坐标和为 1，位移向量的坐标和为 0。$S1$ 的坐标为 $A=(A_0,A_1,A_2)$。令
```math
 \tau=-A_2,\quad l=A_0-A_2,\quad r=A_1-A_2,\quad s=A_0-A_1,
 \qquad \kappa=\frac{1-r}{l},\qquad a=\frac{\tau}{l},\qquad b=\frac{\tau}{r}.
```
由于
```math
 A_j=\frac{1+2\cos(\theta-120^\circ j)}3,\quad
 l=\cos\theta+\frac{\sin\theta}{\sqrt3},\quad
 r=\frac{2\sin\theta}{\sqrt3},\quad s=l-r ,
```
有
```math
 \begin{gathered}
 1<l\le 2/\sqrt3,\quad 0<r,s,\kappa<1,\quad l^2-lr+r^2=1,\\
         0<a=\frac{1-\kappa}{3}<\frac13<b .
 \end{gathered}                                                   \tag{1}
```
最后一个不等式例如可由 $A_1<2\tau$ 得到，后者等价于 $1-\cos\theta<\sin\theta/\sqrt3$。对任一点 $x$，反射公式是
```math
    Sx=(A_0-s x_1-l x_2,\ A_1-r x_1+s x_2,\ -\tau+l x_1+r x_2).
                                                                    \tag{2}
```
对位移向量使用同一式但去掉 $A$。反射轴方程为 $x_1-\kappa x_2=a$。

写 $h=\min_{P}x_0$，则 $P$ 在边长比例 $1-h$ 的小三角形中，面积给出
```math
               h\le1-1/\sqrt7<5/8 .
```
对 $v=d,e$，由 $1+v\in T$ 及 $P+v\subseteq T$，有
```math
                v_1,v_2\ge0,\qquad 0<-v_0=v_1+v_2\le h .
```
记 $H=\max_{B}x_0$，因 $B$ 三重对称，这也是另两坐标各自的最大值。令 $t=1-H$。由 $B\subseteq T\cap ST$，$B$ 不含大顶点，故 $t>0$。而 $H\ge1+v_0$，故 $t\le h$。

以下两个区域均在 $P$ 中。

* 附顶角 1 的实心小三角形 $x_1+x_2\le t$，在此及下文均默认 $x\in T$。其内部 $x_0>H$，故不能由 $B$ 覆盖，又有 $x_1,x_2<h$，故也不属于 $\omega P,\omega^2 P$。闭性给出整个小三角形。
* 区域 $x_1/a+x_2/b\le1,\ x_1,x_2\le h$。在其内部，由 (2) 可知 $Sx$ 的第 2 个坐标为负，所以也只能由 $P$ 覆盖。

尤其，$P$ 含有以 $(x_1,x_2)=(0,0),(t,0),(0,\min(h,b))$ 为端点、分别沿母图两条邻边的线段。这里没有假设 $P$ 凸。

## 2. 反射轴的两侧

$P+v$ 的内部不碰反射轴，否则它与镜像内部重叠。上节的两个强制覆盖区域有公共内点，内部的并连通。把它们平移 $v$ 后只能都在反射轴的同一侧。用上节两条线段的端点，得以下二选一。

* 第一侧满足 $v_1-\kappa v_2\le a-t$。由 $S(1+v)\in T$ 及 (2)，有
  ```math
       0\le -\tau+l v_1+r v_2
          =v_2+l(v_1-\kappa v_2-a)\le v_2-lt .                    \tag{3}
  ```
* 第二侧满足 $v_1-\kappa v_2\ge a+\kappa\min(h,b)$。于是 $v_1\ge1/3$。事实上若 $h\le1/3$，则 $v_1\ge a+\kappa v_1$，由 (1) 即得。若 $h>1/3$，则 $v_1>1/3$。

由 (2)，$P$ 和 $SP$ 的第 0 个坐标最大值分别为 1 和 $A_0$，均在所选顶角达到。因此
```math
            t=\min_{v=d,e}\{v_1+v_2,\ 1-A_0+s v_1+l v_2\}.       \tag{4}
```
第一侧的两个量都严格大于 $t$，由 (3) 及 $l>1$ 即得。因此至少有一个位移在第二侧。

至少有一个位移在第一侧。否则若 $h\le1/3$，两个位移必都有 $v_1=1/3,v_2=0$，与互异性矛盾。若 $h>1/3$，则原点的三个坐标都是 $1/3$，不在 $P,\omega P,\omega^2P$ 中，只能由后四份覆盖。反射固定原点，所以至少有一个 $-v\in P$（这里 $-v$ 是复平面上的点）。其第 1 个重心坐标是 $1/3-v_1<0$，仍矛盾。

故可设 $d$ 在第一侧、$e$ 在第二侧。

## 3. 两个靠近 $1/3$ 的坐标

记
```math
 \alpha=l-1,\quad x=d_1,\quad D=1/3-d_2,\quad z=e_1-1/3,\quad y=e_2.
```
有 $0<\alpha<1,\ x,y,z\ge0$。另有 $D\ge0$，因为若 $h\le1/3$ 则 $d_2\le h$，若 $h>1/3$ 则按上节原点论证只能是 $-d\in P$，给出 $d_2\le1/3$。

由 (3)，$t\le1/(3l)<1/3$。所以 (4) 的最小项只能是第二侧的镜像，得
```math
                 t=\frac{1-\alpha}{3}+s z+l y .
```
第一侧的轴不等式和 (3) 给出
```math
    \frac{\alpha/3+rD}{l}\ \le\ x\
           \le\ \frac{\alpha}{3}-s z-l y-\kappa D,\qquad
                D+l s z+l^2 y\le\frac{\alpha^2}{3}.               \tag{5}
```
于是
```math
              h\ge d_1+d_2
                 \ge\frac13+\frac{\alpha/3-sD}{l}>\frac13.
```
所以 $-d\in P$，并且 $S(e-d)\in T$。考察后者的第 1 个重心坐标，
```math
\begin{aligned}
 0&\le -\alpha/3-r z+r x+s(y+D)\\
  &\le -(1-r)\alpha/3-r(1+s)z+(s-r l)y+(s-r\kappa)D\\
  &\le -(1-r)\alpha/3+\kappa(D+l^2 y)\\
  &\le -\kappa l\alpha/3+\kappa\alpha^2/3<0 .
\end{aligned}
```
第三行用到 $s-r\kappa=\kappa,\ s-r l\le\kappa l^2$，均由 (1) 可算出。矛盾即证。
