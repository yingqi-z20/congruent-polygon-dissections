# 最高支撑线与偏转三轴的两个朝向

> 研究稿，未经同行评审 · [结果导读](../../RESULTS.md) · [复核范围](../../VERIFICATION.md) · [在先工作](../../PRIOR-ART.md)

沿用[偏转六阶群的归约](rank.md)和[邻近顶角的反射轴](near.md)第 1 节的坐标、记号与强制覆盖区域。母图顶点为 $1,\omega,\omega^2$，$\omega=e^{2\pi\mathrm i/3}$。七份为
```math
 P,\quad \omega P,\quad \omega^2 P,\quad
 D=\omega^i(P+d),\quad E=\omega^j(P+e),\quad SD,\quad SE .
```
其中 $S z=e^{\mathrm i\theta}\bar z,\ 0<\theta<60^\circ$，除前三个居中放置外的四份合成六阶群不变的 $B$，且 $1\in P$。位移 $d,e$ 互异。仍用重心坐标，点坐标和为 1，位移坐标和为 0。记
```math
 h=\min_P x_0,\quad H=\max_B x_0,\quad t=1-H,\quad
 h_v=v_1+v_2\quad(v=d,e).
```
所有这些量都在本篇保持此意义。注意 $T$ 为闭正三角形。

## 1. 与朝向无关的界

由 $B$ 关于原点三重旋转对称，$P+d,P+e$ 全在 $B$ 中，所以 [near.md 第 1 节](near.md) 的强制覆盖结论仍适用，且
```math
            0<a\le t\le h_v\le h<5/8,\qquad t\le1/3 .           \tag{1}
```
首个 $a\le t$ 因 $x_0=H$ 的任意 $x\in B$ 都给
```math
                  0\le (Sx)_2=-\tau+l x_1+r x_2\le -\tau+l t.
```

为证末项，可设 $h>1/3$。原点必由 $B$ 覆盖，反射和旋转均固定它，故某个 $v=d,e$ 满足 $-v\in P$，此处 $-v$ 指复平面中的点。它的三个重心坐标是 $1/3+h_v,1/3-v_1,1/3-v_2$。后两个均小于 $h$，且不会同时为零，因 $h_v<5/8$。

还有 $-v\in B$。否则由闭性，$P$ 在 $-v$ 附近填满整个母图相对邻域。若 $-v$ 在母图内部，则对应平移旋转的放置及其镜像都含原点的开邻域，矛盾。若在一条边的相对内部，则两份在原点处都含半圆邻域。为了内部不交，两者只能恰好互补，因此通过原点的直径线就是反射轴。这条直径与母图一边平行，不符合 $0<\theta<60^\circ$。故
```math
           1/3+t\le 1/3+h_v\le H=1-t,
```
得到 (1)。

## 2. 三个坐标的最高支撑线

写 $\Delta=d-e,\ \Delta'=S\Delta$。对 $x\in B$ 满足 $x_0=H$，点 $\omega^k x$ 的第 $k$ 个重心坐标也等于 $H$。下表列出若由某一份覆盖，必须满足的两个条件。所有下标取模 3。

| 放置 | 必在 $P$ 中的点 | 必要符号 |
|---|---|---|
| $D$ | $\omega^{k-i}x-d$ | $\Delta_{k-i}\ge0$ |
| $SD$ | $\omega^{-k-i}Sx-d$ | $\Delta'_{k+i}\ge0$ |
| $E$ | $\omega^{k-j}x-e$ | $\Delta_{k-j}\le0$ |
| $SE$ | $\omega^{-k-j}Sx-e$ | $\Delta'_{k+j}\le0$ |

例如若由 $D$ 覆盖，把位移换成 $e$ 所得的点仍在 $B$ 中，所以 $H-\Delta_{k-i}\le H$。其他三行同理。只需闭集覆盖，无需在支撑线上假定覆盖唯一。

## 3. 朝向 $(i,j)=(0,1)$

**命题。** 这种配置中，$D$ 只能在 [near.md 第 2 节](near.md)所说的第二侧放置其附顶角的强制区域。特别地 $d_1\ge1/3$，若 $h>1/3$ 则 $d_1>1/3$。

反设在第一侧，则
```math
       d_1-\kappa d_2\le a-t,\qquad d_2\ge l t>t,\qquad
                            d_1<d_2,\quad d_1<1/3 .              \tag{2}
```
这里第三式来自 $t\ge a,\ \kappa<1$，第四式来自 $h_d\le h<5/8$。取 $k=0$，表中 $D,SD$ 两行均不可能。事实上两份的第 0 坐标最大值分别为 $1-h_d$ 和 $A_0-s d_1-l d_2$，由 (2) 均严格小于 $H$。

按[轴向投影命题](tilt.md)第 2 节，
```math
       \big(-(1+s)\Delta_1-(1+l)\Delta_2\big)
       \big(-r\Delta_1+(1+s)\Delta_2\big)\ge0 .
```
这正是取 $\Delta_0+\Delta'_0,\ \Delta_2+\Delta'_1$ 的乘积，两个量是对应轴向投影乘以相同的非零因子。因此 $\Delta_1\ne0$，且
```math
        -\frac{1+s}{1+l}
               \le\frac{\Delta_2}{\Delta_1}\le\frac r{1+s}.
```
由 $\Delta'_1=-r\Delta_1+s\Delta_2,\ \Delta'_2=l\Delta_1+r\Delta_2$，知
```math
       \operatorname{sgn}\Delta'_1=-\operatorname{sgn}\Delta_1,
       \qquad
       \operatorname{sgn}\Delta'_2=\operatorname{sgn}\Delta_1.    \tag{3}
```

### 3.1 若 $\Delta_1>0$

取 $k=1$。$SD,SE$ 由 (3) 均不可能，$D$ 要求 $x_1\ge d_2$，与 $x_1\le t<d_2$ 矛盾。因此只能由 $E$ 覆盖，即 $x-e\in P$。这要求
```math
                    H+h_e\le 1,\qquad h_e=t .
```
由 $S(1+e)\in T$ 得 $s e_1\ge\tau-r t\ge(l-1)/3$，最后一步用 $t\le1/3$ 及 $3\tau=l+r-1$。另一方面，由 (2) 有
```math
            e_1=t-e_2<\Delta_2\le\frac r{1+s}(d_1-e_1).
```
故
```math
           e_1<\frac r{1+l}\,d_1<\frac{l-1}{3s},
```
其中 $r s=l^2-1$，矛盾。

### 3.2 若 $\Delta_1<0$

取 $k=0$，只能由 $E$ 覆盖，因为 $D,SD$ 已排除，而 $\Delta'_1>0$ 排除 $SE$。故 $\Delta_2\le0$。

再取 $k=2$。$SD$ 被 $\Delta'_2<0$ 排除，$SE$ 被 $\Delta'_0=-s\Delta_1-l\Delta_2>0$ 排除。$E$ 要求 $x_1\ge e_2$，但 $x_1\le t<d_2\le e_2$。所以只能由 $D$ 覆盖，且 $\Delta_2=0$。

最后以
```math
             L=\{x_2:x\in B,\ x_0=H\},\qquad
             Y=\{y_1:y\in P,\ y_2=H-d_2\}
```
表示支撑线上的紧集。由 $k=0$ 时必由 $E$ 覆盖，得 $L=Y+e_1$。正向包含由 $y=\omega^2x-e\in P,\ e_2=d_2$ 得出，反向包含由 $\omega(P+e)\subseteq B$ 得出。同理，$k=2$ 时必由 $D$ 覆盖，得 $L=Y+d_1$。因 $L$ 非空有界，必 $d_1=e_1$，仍矛盾。命题得证。

## 4. 顶角邻接的整块三角形

设
```math
       F=\{x\in T:x_1/a+x_2/b\le1\},\quad W=(1-b,0,b),\quad
       c=a+\kappa b .
```
由 [near.md](near.md) 的反射公式，有
```math
\begin{gathered}
 a=(1-\kappa)/3,\quad b=\frac{1+2\kappa}{3(1+\kappa)},\quad
 c=\frac{1+\kappa+\kappa^2}{3(1+\kappa)},\\
 a+b+c=1,\quad 0<a<1/3<c<b<1/2,\quad
 (1+\kappa)b=\kappa+a,\qquad l-(1+\kappa)r=\kappa .
\end{gathered}                                                   \tag{4}
```
在本节及下一节，设 $i=0$ 且 $D$ 在第二侧。于是 $d_1\ge1/3$。

先证 $F\subset P$。记 $M_1=\max_P x_1$，有
```math
               M_1\le H-d_1=1-t-d_1 .
```
凡 $x\in F$ 满足 $x_0>M_1$，都不能属于 $\omega^2P$，因为 $(\omega x)_1=x_0$。又因 $x_1\le a<1/3\le h$，它不属于 $\omega P$。而 $F$ 内部都在 $ST$ 外，故
```math
         F\cap\{x_0\ge 1-m\}\ \subset P,\qquad m=\min(b,t+d_1).
```
这里由闭性补上边界。这个凸区域包括 $(1-m,0,m)$，与原先的强制区域有公共内点，故平移 $d$ 后仍在第二侧。于是
```math
                   d_1-\kappa d_2\ge a+\kappa m.
```
若 $m=t+d_1$，则 $(1-\kappa)d_1\ge a+\kappa t\ge(1+\kappa)a$，于是 $t+d_1\ge 2/3>b$，矛盾。故 $m=b$，即 $F\subset P$。特别地
```math
        h\le1-b,\qquad d_1\ge c+\kappa d_2>1/3,\qquad
                       d_2\le\frac a{1+\kappa} .                  \tag{5}
```
最后一个界用 $h_d\le h\le1-b=a+c$。

## 5. 两个不同朝向

由于 $d_1>1/3$，必有 $h>1/3$。由第 1 节，必是 $-e\in P$，故 $e_1,e_2\le1/3$。以下分别讨论 $j=2$ 和 $j=1$。对 $q\in F+e$，$\omega^j q$ 的反射轴函数为
```math
       (\omega^j q)_1-\kappa(\omega^j q)_2-a .
```
它在 $F+e$ 上不能既取正又取负，否则 $E,SE$ 内部相交。

### 5.1 当 $j=2$

轴函数为 $q_2-\kappa q_0-a$。在 $q=W+e$ 处等于 $e_2+\kappa h_e>0$，用了 (4)。在 $q=1+e$ 处也应非负，故
```math
 e_2\ge a+\kappa-\kappa h_e
       \ge a+\kappa b=c>1/3 .
```
矛盾。

### 5.2 当 $j=1$

轴函数为 $q_0-\kappa q_1-a$。在 $1+e$ 处至少为 $b-\kappa/3-a=b-1/3>0$，因 $h_e\le h\le1-b,\ e_1\le1/3$。在 $W+e$ 处也应非负，故
```math
                         h_e+\kappa e_1\le c<b .                 \tag{6}
```

现证 $F+d,\ \omega(F+e)$ 内部必相交。固定 $x_2=z$，则要找到满足 $x_0+x_1=1-z$ 的一对坐标，使
```math
\begin{aligned}
 d_1&< x_1 <d_1+a-\frac a b(z-d_2),\\
 e_2&< x_0 <e_2+b-\frac b a(z-e_1),\\
 z&>\max(d_2,e_1).
\end{aligned}
```
记 $z_0=\max(d_2,e_1)$。在 $z=z_0$ 时，上两行两个区间的长度都正，因为 $e_1\le1/3<b,\ d_2<a$。下端点和小于 $1-z_0$，因为 (5)、(6) 分别给出 $d_1+h_e<1,\ h_d+e_2<1$。

只需证上端点和大于 $1-z_0$，即
```math
             d_1+e_2+z_0>c+\frac a b(z_0-d_2)
                                  +\frac b a(z_0-e_1).
```
若 $z_0=e_1$，由 $d_1\ge c,\ e_1+e_2>0,\ a/b<1$ 即得。若 $z_0=d_2$，据 (5) 只需证明
```math
            (1+\kappa)d_2+e_2>\frac b a(d_2-e_1).
```
由 $a/b=r/l$ 及 (4)，这等价于 $l e_1+r e_2>\kappa d_2$，而
```math
                l e_1+r e_2\ge\tau=l a>\kappa d_2
```
来自 $S(1+e)\in T$ 及 (5)。故在 $z$ 略大于 $z_0$ 时仍能同时满足三行严格不等式，导致内部相交。矛盾。

至此，若 $i=0$ 且 $j\ne0$，第二侧总不可能。结合第 3 节，**朝向 $(0,1)$ 已全部排除**。
