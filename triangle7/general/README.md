# 正三角形七等分：一般朝向的一阶分类

本篇处理相对运动的线性部分不限于六阶、十二阶群的一般情形。结论分三层：手工证明的定理 1 至 4，计算机辅助的有限群普查，以及尚未解决的部分。**正三角形七等分本身仍未判定**，本篇不改变这一点。

设正三角形 $T$ 分成七个全等的有限闭多边形并，各份内部两两不交，可不连通，允许翻面。取一份为原型 $P$，七份为 $g_iP$，其中一个 $g_i$ 为恒等。记 $G$ 为各 $g_i$ 的线性部分生成的群，$H=G\cap SO(2)$，$\omega=e^{2\pi\mathrm i/3}$。

旧稿已有的结论如下，本篇直接引用。它们都是未经独立审阅的证明稿。

* 全部保向时不可行，见[保向定理](../direct.md)。以下总有反向的份。
* $H$ 含半转或 $\omega$，见[反射篇](../../triangle_more/result/reflect/large.md)。
* 若 $\omega\notin H$，则 $H$ 是偶数阶有限群，阶为 10 的倍数，见[无限角群篇](../../triangle_more/result/reflect/infinity.md)和[偶数阶篇](../../triangle_more/result/reflect/even.md)。
* 线性部分全在任意轴向的六阶二面体群内，或全在保持 $T$ 边方向的十二阶群内时不可行，见[偏转三轴归约](../reflect3/rank.md)及其[后续](../next/README.md)、[正置六阶群](../d3.md)、[带翻面局部检验](../mixed.md)。

## 0. 结论

**主族。** 称七个线性部分组成主族 $\mathfrak F$，若适当选原型后它们是
```math
   1,\ \omega,\ \omega^2,\qquad u,\ v,\qquad \sigma' u,\ \sigma' v,          \tag{0.1}
```
其中 $u,v$ 是旋转，$\sigma'$ 是反射。即三份互差 $120^\circ$ 旋转，另四份分成两对，两对各自由同一个线性反射联系。下文也写作 3+2+2。[偏转三轴归约](../reflect3/rank.md)的式 (1) 是 $u,v\in\mu_3$ 的特例。

**定理 1（一般偏转）。** 取 $G$ 中一个反射的轴为实轴。若 $T$ 的边法向 $\nu$ 满足 $\nu^2\notin H\cdot\mu_\infty$，$\mu_\infty$ 为全体单位根，则第 1 节的 Laurent 多项式 $\Delta_s$ 对每个 $s\equiv3\pmod 6$ 都是非零实常数。见第 2 节。

**定理 2（无半转的无限角群）。** 设 $-1\notin H$ 且 $H$ 无限。则 $G$ 含一个反射 $\sigma$，其轴平行于 $T$ 的一条边，并且适当选原型后，七个线性部分为
```math
        1,\ \omega,\ \omega^2,\qquad u,\ v,\qquad u\sigma,\ v\sigma,    \tag{0.2}
```
其中 $u,v\in H$ 不全是单位根。

这是主族，公共反射为 $\sigma'=uv\sigma$，因为 $\sigma'u=v\sigma$，$\sigma'v=u\sigma$。几何上，后四份是原型转 $u,v$，以及原型关于一条平行于边的轴的镜像转 $u,v$。两种手性的份数为 5 和 2。反过来，(0.2) 满足证明中用到的全部一阶条件。见第 3 节。

**推论。** 若 $H$ 无限，则 $-1\in H$，或七份的朝向为 (0.2)。

**定理 3（主族通过全部一阶条件）。** 设 $H=\mu_m$，$m$ 为奇数且 $3\mid m$。对任意 $u,v\in\mu_m$ 和 $G$ 中任意反射 $\sigma'$，朝向 (0.1) 在三种轴型下都满足第 4 节的必要条件 N1 至 N4。见第 5 节。因此仅靠这些一阶条件无法排除主族。六阶群的情形当初就是靠位置和几何排除的。

**普查（计算机辅助）。** 对奇数阶的有限群 $G=D_m$，$3\mid m$，枚举全部含恒等的七元朝向重集，保留通过 N1 至 N4 且生成全群者。结果见第 6 节。

* 偏轴型，$m\le 105$：除 $m=15,21,39,105$ 各有一个零星类外，幸存者全在主族内。
* 中线型与沿边型，$m\le 63$：非主族的类只出现在 $m=3,15,21,39,45$。$m=3$ 的一类属于旧稿已排除的六阶群情形。$m=21$ 的沿边型留下 1051 类，其中主族只有 64 类，$7\mid m$ 时模 7 的条件在这一型下很弱。其余各处的非主族类不超过 15 个。
* 偶数阶群的幸存类很多，例如偏轴的十二阶群有 53 类。偶数频率不带一阶信息，这些条件在偶数阶时很弱。

**定理 4（无限情形的位置）。** 在定理 2 的情形，再设 $u/v$ 不是单位根，且 $u$、$v$、$uv$ 都不属于 $\mu_3$。记 $o$ 为 $T$ 的中心，$r$ 为绕 $o$ 转 $120^\circ$ 的旋转。则七份为
```math
     P,\ rP,\ r^2P,\qquad gP,\ g\tau P,\qquad \Theta gP,\ \Theta g\tau P ,     \tag{0.3}
```
其中 $g$ 是线性部分为 $u$ 的保向运动，$\tau$ 是关于一条平行于 $T$ 某边的直线的反射，$\Theta$ 是关于过 $o$ 的一条直线的反射。即三份绕中心互为旋转像，后四份是轴对称图形 $g(P\cup\tau P)$ 及其关于一条过中心的轴的镜像。$u,v,u/v,uv$ 都不是单位根时条件成立。证明用二阶矩，见第 7 节。这与六阶群情形的位置结论平行。

**本质遗留型。** 不含半转时，$H$ 无限的情形由定理 2 只剩主族的子族 (0.2)，$H$ 为奇数阶有限群的情形在已普查的范围内除少数零星类外也只剩主族。主族的排除分位置和几何两步。定理 4 完成了无限情形的位置一步，例外只有 $u/v$ 是单位根，或 $u,v,uv$ 之一属于 $\mu_3$ 这四种特殊转角，那里只有部分位置结论。余下的是形状 (0.3) 的几何排除，没有做，目前只有部分限制，见第 7.5 小节末尾和第 7.6 小节。记 $\ell$ 为 $\tau$ 的轴。若 $o$ 在 $g(\ell)$ 上，则 $g(P\cup\tau P)$ 在 $r$ 下不变，且 $o$ 属于 $P$。否则把相差六次单位根的外法向看作同一个，$g(P\cup\tau P)$ 的边的外法向沿转角 $\arg(v/u)$ 排成若干段，每段至少相连三项，后四份之并的边界在每一段连同其后一项上至少有四项，互异的外法向不少于 24 个。有限奇数阶的主族两步都没有做。含半转的情形（偶数阶有限群，或含半转的无限群）一阶条件留下的类型繁多，本篇未处理。

## 1. 记号与一阶方程

**坐标。** 任取一份反向放置，以其线性部分的反射轴为实轴，记 $Sx=\bar x$。保向份的线性部分写成 $x\mapsto u_ix$，反向份写成 $x\mapsto u_i\bar x$，$|u_i|=1$。这时 $S\in G$，所以每个 $u_i\in H$，并且 $H$ 就是全体 $u_i$ 生成的群。原型的 $u=1$，选定的那份反向放置也有 $u=1$。

**群与类。** 令 $\Gamma\subset S^1$ 为全体 $u_i$、$P$ 和 $T$ 各边的单位外法向以及 $-1$ 生成的乘法群。它有限生成。商去挠子群得自由阿贝尔群 $\Lambda$，$v$ 的类记作 $[v]$。$H$ 的像记作 $\Lambda_H$。在 Laurent 环 $\mathbb C[\Lambda]$ 中记单项式为 $Z^{e}$。星号表示系数取共轭、指数取负。这些记号与[无限角群篇](../../triangle_more/result/reflect/infinity.md)第 1 节一致。

$T$ 的三个外法向为 $\nu,\omega\nu,\omega^2\nu$，同属一类，记 $z=[\nu]$。

**Hadwiger 量。** 对多边形并 $Q$ 和单位向量 $n$，记 $\ell_Q(n)$ 为外法向等于 $n$ 的边的总长。对奇数 $s$ 定义
```math
      L_s(Q)=\sum_n \ell_Q(n)\,n^sZ^{[n]}\in\mathbb C[\Lambda].
```
在等分中，一条内部分界线两侧的边长相等而外法向相反。因 $s$ 为奇数且 $[-n]=[n]$，两侧贡献相消，故 $\sum_iL_s(g_iP)=L_s(T)$。保向运动把外法向 $n$ 变为 $u n$，反向运动变为 $u\bar n$。于是
```math
  L_s(g_iP)=u_i^sZ^{[u_i]}L_s(P)\ \text{（保向）},\qquad
  L_s(g_iP)=u_i^sZ^{[u_i]}L_s(P)^*\ \text{（反向）}.
```
设 $T$ 边长为 $a$，则 $L_s(T)=a\nu^s(1+\omega^s+\omega^{2s})Z^z$。记
```math
   A_s=\sum_{\text{保向}}u_j^sZ^{[u_j]},\quad
   B_s=\sum_{\text{反向}}u_j^sZ^{[u_j]},\quad
   \Delta_s=A_sA_s^*-B_sB_s^*,\quad
   c_s=\begin{cases}3a,&3\mid s,\\0,&3\nmid s.\end{cases}
```
$A_s,B_s,\Delta_s$ 都在 $\mathbb C[\Lambda_H]$ 中，且 $\Delta_s^*=\Delta_s$。写 $L_s=L_s(P)$，得到

```math
          A_sL_s+B_sL_s^*=c_s\nu^sZ^z .                         \tag{E1}
```
取星号并消去 $L_s^*$，
```math
   \Delta_sL_s=c_s\bigl(\nu^sZ^zA_s^*-\nu^{-s}Z^{-z}B_s\bigr).   \tag{E2}
```

$\mathbb C[\Lambda]$ 按 $\Lambda/\Lambda_H$ 的陪集分解成自由 $\mathbb C[\Lambda_H]$ 模的直和。把 $L_s$ 在陪集 $\kappa$ 上的部分记作 $L_s^{\kappa}$，则 $(L_s^*)^{\kappa}=(L_s^{-\kappa})^*$。乘以 $A_s,B_s$ 不改变陪集。

## 2. 一般偏转与计数引理

**定理 1。** 若 $2z\notin\Lambda_H$，则对每个 $s\equiv3\pmod6$，$\Delta_s$ 是非零实常数，并且
```math
   L_s^{z}=\frac{c_s\nu^s}{\Delta_s}Z^zA_s^*,\qquad
   (L_s^{-z})^*=-\frac{c_s\nu^s}{\Delta_s}Z^zB_s^* .
```

条件 $2z\notin\Lambda_H$ 就是 $\nu^2\notin H\cdot\mu_\infty$。

**证明。** 略去下标 $s$，此时 $c\ne0$。陪集 $z$ 与 $-z$ 不同。令 $X=L^{z}$，$Y=(L^{-z})^*$，二者的指数都在陪集 $z$ 中。(E1) 在陪集 $z$ 和 $-z$ 上的分量，后者再取星号，给出
```math
   AX+BY=c\nu^sZ^z,\qquad B^*X+A^*Y=0 .
```
消元得 $\Delta X=c\nu^sZ^zA^*$，$\Delta Y=-c\nu^sZ^zB^*$。若 $\Delta=0$，则 $A=B=0$，与第一式矛盾。故 $\Delta\ne0$，且在 $\mathbb C[\Lambda_H]$ 中 $\Delta\mid A^*$、$\Delta\mid B^*$。取星号得 $\Delta\mid A$、$\Delta\mid B$，于是 $\Delta^2\mid AA^*-BB^*=\Delta$。$\Delta$ 是 Laurent 环的单位，即单项式。由 $\Delta^*=\Delta$ 知它是实常数。$\square$

**计数引理。** 设 $\Lambda'$ 是自由阿贝尔群，$\tilde A,\tilde B\in\mathbb Z[\Lambda']$ 系数非负，系数和 $a,b\ge1$，$a+b=7$。若 $\tilde A\tilde A^*-\tilde B\tilde B^*$ 是常数，则 $\tilde A,\tilde B$ 都是单项式的整数倍。

**证明。** 设系数为 $a_e,b_e$。非零位移上的系数总和相等给出 $a^2-\sum a_e^2=b^2-\sum b_e^2$，即
```math
          \sum a_e^2-\sum b_e^2=7(a-b).
```
不妨 $a>b$。若 $(a,b)=(6,1)$，则 $\sum a_e^2=36$。若 $(a,b)=(5,2)$，则 $\sum a_e^2\in\{23,25\}$，而 5 的分拆的平方和只能取 $25,17,13,11,9,7,5$，故为 25，从而 $\sum b_e^2=4$。若 $(a,b)=(4,3)$，则 $\sum a_e^2\in\{10,12,16\}$，可能的值为 16 或 10。取 16 时 $\sum b_e^2=9$，都是单项式。取 10 时 $\tilde A$ 的系数为 $3,1$，$\tilde B$ 为三个不同位置。$\tilde A\tilde A^*$ 只有一个正位移，系数 3。用一个一般位置的线性函数给 $\tilde B$ 的三个位置排序 $f_1<f_2<f_3$，三个正位移 $f_2-f_1,f_3-f_2,f_3-f_1$ 须相等，不可能。$\square$

同一计数已出现在[无限角群篇](../../triangle_more/result/reflect/infinity.md)引理的证明末尾。

**推论 2.1。** 设 $-1\notin H$。若 $2z\notin\Lambda_H$，则 $H$ 有限。

证明在第 3.1 小节，与定理 2 的第一步合并。

## 3. 无半转的无限角群

本节设 $-1\notin H$。于是 $H\cong F\times\mu_f$，$F$ 为自由阿贝尔群，$f$ 为奇数，$\Lambda_H\cong F$。称奇数阶单位根为奇根。

### 3.1 沿边反射

令 $s_0=\operatorname{lcm}(3,f)$，它是奇数且 $3\mid s_0$。对 $u\in H$，$u^{s_0}$ 只依赖类 $[u]$，记作 $\chi([u])$，这是 $\Lambda_H$ 到单位圆的同态。令 $\varphi$ 为 $\mathbb C[\Lambda_H]$ 的环自同构 $Z^e\mapsto\chi(e)^{-1}Z^e$，它与星号交换。于是
```math
  \varphi(A_{s_0})=\tilde A:=\sum_{\text{保向}}Z^{[u_j]},\qquad
  \varphi(B_{s_0})=\tilde B:=\sum_{\text{反向}}Z^{[u_j]},\qquad
  \varphi(\Delta_{s_0})=\tilde\Delta:=\tilde A\tilde A^*-\tilde B\tilde B^* .
```
$\tilde A,\tilde B$ 的系数为非负整数，系数和为保向、反向的份数 $a,b$，$a+b=7$，$a,b\ge1$，$\tilde\Delta(1)=7(a-b)\ne0$。在第 1 节的坐标下，原型和选定的反向份的类都是 0，所以 $\tilde A,\tilde B$ 同为单项式的倍数当且仅当全部 $u_i$ 是单位根，即 $H$ 有限。

**引理 3.1。** 设 $-1\notin H$。

1. 若 $2z\notin\Lambda_H$，则 $H$ 有限。
2. 若 $2z\in\Lambda_H$，写 $\nu^2=h_0\zeta_0$，$h_0\in H$，$\zeta_0$ 为单位根，并令 $w=2z$，$\eta=\zeta_0^{-s_0}$。则
```math
        \tilde\Delta\ \mid\ \tilde A^*-\eta Z^{-w}\tilde B \quad\text{在 }\mathbb C[\Lambda_H]\text{ 中}.   \tag{3.1}
```
   若 $\eta\ne-1$，则 $H$ 有限。

$\eta$ 与分解的取法无关，因为改变 $h_0$ 只让 $\zeta_0$ 乘上 $\mu_f$ 的元素。把 $\nu$ 换成 $\omega\nu$ 也不改变 $\eta$。

**证明。** (1) 由定理 1，$\Delta_{s_0}$ 是非零实常数，$\tilde\Delta$ 等于同一常数。由计数引理，$\tilde A,\tilde B$ 是单项式的倍数。

(2) 这时陪集 $z$ 与 $-z$ 相同。令 $X=L_{s_0}^{z}$，(E1) 在该陪集上是 $AX+BX^*=c\nu^{s_0}Z^z$，如 (E2) 消元得
```math
   \Delta\,(Z^{-z}X)=c\nu^{s_0}\bigl(A^*-\nu^{-2s_0}Z^{-w}B\bigr),
```
各项都在 $\mathbb C[\Lambda_H]$ 中。作用 $\varphi$，注意 $\nu^{-2s_0}\chi(w)=\zeta_0^{-s_0}=\eta$，即得 (3.1)。若 $\tilde\Delta=0$，右端为零，把各单项式代成 1 得 $a-\eta b=0$，不可能。故 $\tilde\Delta\ne0$。

设 $\eta\notin\{1,-1\}$。单位根 $\eta$ 不是有理数，可取 $\mathbb Q$ 线性函数 $p_1,p_2:\mathbb C\to\mathbb Q$，使 $p_1(1)=1,p_1(\eta)=0,p_2(1)=0,p_2(\eta)=1$。把 (3.1) 的商逐系数作用 $p_1,p_2$，因 $\tilde\Delta,\tilde A,\tilde B$ 系数为有理数，得 $\tilde\Delta\mid\tilde A^*$ 和 $\tilde\Delta\mid\tilde B$。如定理 1 的证明，$\tilde\Delta^2\mid\tilde\Delta$，$\tilde\Delta$ 是常数，再用计数引理。

设 $\eta=1$。记 $N=\tilde A^*-Z^{-w}\tilde B$，$N=\tilde\Delta Q$，$Q$ 的系数为有理数。代入 1 得 $Q(1)=1/7$。把 $Q$ 写成既约分数乘本原整系数多项式，分母必被 7 整除。由 Gauss 引理，$\tilde\Delta$ 的全部系数被 7 整除。对非零位移 $d$，$\tilde A\tilde A^*$ 在 $Z^d$ 处的系数不超过 $\lfloor a^2/4\rfloor$，因为沿公差 $d$ 的等差序列交替染两色后，所计乘积之和不超过两色总重之积。若 $a,b\le5$，非常数项系数的绝对值至多为 6，只能为零，$\tilde\Delta$ 是常数。若 $(a,b)=(6,1)$，$\tilde B\tilde B^*=1$。假如 $\tilde A$ 有两个不同位置，按一般位置的线性序取最高与最低位置，$\tilde\Delta$ 的最高项系数是这两处系数之积，二者之和至多为 6，积不被 7 整除，矛盾。$(1,6)$ 同理。再用计数引理。$\square$

**定理 2 中 $\sigma$ 的存在。** 设 $H$ 无限。由引理 3.1，$2z\in\Lambda_H$ 且 $\eta=-1$，即 $(-\zeta_0)^{s_0}=1$。于是 $-\zeta_0\in\mu_3\mu_f$，$-\nu^2\in H\mu_3$。写 $-\nu^2=h\omega^k$，$h\in H$，令 $\nu'=\omega^k\nu$，它也是 $T$ 的外法向，且 $-\nu'^2=h\in H$。因此 $\sigma:x\mapsto-\nu'^2\bar x$ 属于 $G$。它是关于直线 $\mathbb R\,\mathrm i\nu'$ 的反射，这条直线平行于 $T$ 的一条边。$\square$

此时 $G$ 不含 $T$ 的中线反射 $M$。否则 $M\sigma$ 是转角为 $180^\circ+120^\circ j$ 的旋转，其三次幂为 $-1\in H$。由[反射篇](../../triangle_more/result/reflect/large.md)，$\omega\in H$，所以三条边方向的反射都在 $G$ 中。

### 3.2 沿边坐标下的三个条件

以下设 $H$ 无限，并改取 $\sigma$ 的轴为实轴，仍记 $Sx=\bar x$。这时 $S=\sigma\in G$，全体 $u_i\in H$，$H$ 由它们生成，$\nu=\pm\mathrm i$，$z=0$。原型的 $u=1$。换用任何一份保向放置作原型，这些性质不变。换用一份反向放置作原型，相当于把图形取镜像，保向与反向互换。所以不妨设 $a>b$。

**(a)** 由[无限角群篇](../../triangle_more/result/reflect/infinity.md)第 1 节的引理，$\Delta_1=0$ 作为 Laurent 多项式成立。该引理不要求 $\omega\notin H$，结论也不依赖实轴的取法，因为转动坐标只让 $B_1$ 乘上一个系数模为 1 的单项式。

**(b)** 对每个 $s\equiv3\pmod 6$，$\kappa_s=c_s\nu^s$ 是非零纯虚数。(E1) 在陪集 0 上为 $A_sX+B_sX^*=\kappa_s$，$X\in\mathbb C[\Lambda_H]$，于是
```math
          \Delta_s\ \mid\ A_s^*+B_s\quad\text{在 }\mathbb C[\Lambda_H]\text{ 中}.       \tag{3.2}
```

**(c)** 由[对称伙伴定理](../../triangle_more/result/partners.md)，有两份的相对运动是 $T$ 的非恒等对称。$G$ 不含中线反射，故这两份同手性，且 $u_i/u_j\in\{\omega,\omega^2\}$。

还要用到：$H$ 无限当且仅当保向份的类不全相同，或反向份的类不全相同。这是因为 $H$ 由保向的 $u_i$ 和反向的两两之比生成。

### 3.3 由 (a) 得到 3+2+2

固定分裂 $H=F\times\mu_f$，把 $u\in H$ 写成 $\rho_{[u]}\zeta(u)$，$\rho$ 是 $\Lambda_H\to F$ 的同构，$\zeta(u)\in\mu_f$ 是奇根。用自同构 $Z^e\mapsto\rho_e^{-1}Z^e$ 作用于 $A_1,B_1$，得
```math
   A'=\sum_e\alpha_eZ^e,\qquad B'=\sum_e\beta_eZ^e,
```
其中 $\alpha_e$（$\beta_e$）是类 $e$ 中各保向（反向）份的 $\zeta(u)$ 之和，属于 $\mathbb Z[\zeta_f]$。条件 (a) 变成 $A'A'^*=B'B'^*$。对系数作用 $\operatorname{Gal}(\mathbb Q(\zeta_f)/\mathbb Q)$ 的元素 $\gamma$，等式仍成立。比较系数，对每个 $\gamma$：

* (P1) $\sum_e|\gamma\alpha_e|^2=\sum_e|\gamma\beta_e|^2$；
* (P2) 对每个非零位移 $d$，$\sum_e\alpha_{e+d}\bar\alpha_e=\sum_e\beta_{e+d}\bar\beta_e$。

称和为零的非空类为消失类，其余非空类为非零类。记 $k_A,k_B$ 为保向、反向的非零类个数。以下反复使用关于单位根的事实。

* (F0) 三个单位根之和为零，则它们成正三角形，即 $\mu_3$ 的一个陪集。两个奇根之和不为零。
* (F1) 至多六个奇根之和为零，则它们是正三角形与正五边形的并，个数为 3、5 或 6。
* (F2) 四个单位根之和为零，则它们是两对相反数。
* (F3) 五个单位根之和为零，则它们成正五边形，或是一个正三角形加一对相反数。
* (K) $\alpha\in\mathbb Z[\zeta_f]$ 对所有 $\gamma$ 有 $|\gamma\alpha|=1$，则 $\alpha=\pm\eta$，$\eta$ 为奇根。
* (M) $\alpha\in\mathbb Z[\zeta_f]$ 非零，则 $|\gamma\alpha|^2$ 对 $\gamma$ 的平均值至少为 1，等号仅当所有 $|\gamma\alpha|=1$。

(F0) 至 (F3) 是极小消失和在权不超过 6 时的分类：极小者只有相反对、正三角形、正五边形，以及权 6 的 $\zeta_5+\zeta_5^2+\zeta_5^3+\zeta_5^4-\omega-\omega^2$ 的旋转，后者含阶的奇偶不同的项，见 Poonen 与 Rubinstein, *The number of intersection points made by the diagonals of a regular polygon*, SIAM J. Discrete Math. 11 (1998) 第 3 节。五项的情形另见[短消失和引理](../../triangle_more/result/odd7.md)。(K) 是 Kronecker 定理，(M) 是算术几何平均不等式加上范数为非零整数。正三角形和正五边形各自由同奇偶的单位根组成，这里把单位根按阶的奇偶分成两类，下文称为奇偶性。

**命题 3.2。** 设 $-1\notin H$，$H$ 无限，$a>b$。则以下之一成立。

1. $(a,b)=(5,2)$。保向份为 $\tau,\omega\tau,\omega^2\tau,u,v$，反向份为 $c\bar u,c\bar v$，其中 $c\in H$。
2. $(a,b)=(6,1)$。保向份为某个 $v\mu_5$ 的五份和另一份 $u$，$[u]\ne[v]$。

**证明。** 由 (F1)，消失类是正三角形或正五边形，或两个正三角形。$A'=0$ 与 $B'=0$ 等价，这时两种手性的份数都属于 $\{3,5,6\}$，和不为 7。所以 $A',B'\ne0$。取 $\Lambda_H$ 上一般位置的线性序。$A'A'^*$ 的最高位移项是最高与最低非零类系数之积，故 $k_A=1$ 当且仅当 $k_B=1$。

**$(6,1)$。** $B'$ 是系数为奇根的单项式，$A'=\alpha Z^{e_0}$，由 (P1) 和 (K)，$\alpha=\pm\eta$。$H$ 无限，故保向份有消失类。若它是正三角形，类 $e_0$ 有三份，$\zeta_1+\zeta_2+\zeta_3\mp\eta=0$。取负号时是三个奇根和一个偶阶根，与 (F2) 矛盾。取正号时是四个奇根，与 (F1) 矛盾。若它是正五边形，得到第 2 条。

**$(5,2)$。** 反向两份没有消失类，保向份的消失类至多是一个正三角形。

若 $k_A=k_B=1$，反向两份同类，$\beta=\eta'(1+y)$。$H$ 无限迫使保向份有正三角形类，另两份同在类 $e_0$，$\alpha=\eta(1+x)$。由 (P1)，$x+\bar x=y+\bar y$，$y=x^{\pm1}$。

若 $k_B=2$，反向两份异类，系数是奇根。(P1) 右端为 2，由 (M)，$k_A=2$，两个非零类的系数为 $\epsilon_1\eta_1,\epsilon_2\eta_2$，$\epsilon_i=\pm1$。(P2) 中唯一的正位移项给出 $\epsilon_1\epsilon_2\eta_1\bar\eta_2$ 等于奇根，故 $\epsilon_1=\epsilon_2$。若同为 $-1$，每个非零类添上 $\eta_i$ 后成为奇根的消失重集，由 (F1) 该类有 2、4 或 5 份。两个非零类共有 5 份或 2 份，视有无正三角形类而定，无法凑成。若同为 $+1$，类 $W$ 满足 $\sum W-\eta=0$，其中恰有一个偶阶根。$|W|=2$ 时与 (F0) 矛盾，$|W|=3$ 时与 (F2) 矛盾。$|W|=4$ 时由 (F3)，正五边形奇偶性不符，只能是相反对 $\{\eta,-\eta\}$ 加三个奇根成的正三角形。所以每个非零类是单独一份，或一份加一个正三角形。总数为 5，故保向份是一个正三角形加两份 $u,v$，$[u]\ne[v]$。再由 (P2) 的正位移项，$u'/v'=(u/v)^{\pm1}$，$u',v'$ 为反向两份。

两种子情形都得到：保向份为正三角形 $\tau\mu_3$ 与 $u,v$，反向份 $u',v'$ 满足 $u'/v'=(u/v)^{\pm1}$。若 $u'/v'=v/u$，取 $c=u'u$。若 $u'/v'=u/v$，取 $c=u'v$ 并交换 $u',v'$ 的名称。都有 $\{u',v'\}=\{c\bar u,c\bar v\}$。

**$(4,3)$。** 需证不可能。

设 $k_A=k_B=1$。反向三份同类且和非零。$H$ 无限迫使保向份为一个正三角形类加单独一份，$\alpha$ 是奇根。由 (P1) 和 (K)，反向三份之和为 $\pm\eta'$，如 $(6,1)$ 的情形与 (F1)、(F2) 矛盾。

设 $k_A,k_B\ge2$。这时没有消失类：保向份若有正三角形只剩一份，反向份若成正三角形则 $B'=0$。

若 $k_B=3$，反向三份各占一类，$B'B'^*$ 的常数项为 3。三个类不成等差时有三个正位移项，系数都是奇根。成等差时有两个，公差处的系数是两个奇根之和，由 (F0) 不为零，两倍公差处是奇根。由 (P1) 和 (M)，$k_A\le3$。$k_A=2$ 时 $A'A'^*$ 只有一个正位移项，矛盾。$k_A=3$ 时保向份的类大小为 $2,1,1$，各类系数模为 1。两份的那一类之和为 $\pm\eta$，由 (F0) 取负号，记为 $-\eta$，另两类系数为奇根 $\eta_1,\eta_2$。$A'A'^*$ 的正位移项中，含两份类的两项系数是奇根的相反数。若三类不成等差，这样的项无法等于 $B'B'^*$ 的任何一项，或项数不符。若成等差，项数迫使反向三类也成等差，两倍公差项迫使两份类居中，公差项给出 $-(\eta\bar\eta_1+\eta_2\bar\eta)$ 等于两个奇根之和，即四个奇根之和为零，与 (F1) 矛盾。

若 $k_B=2$，反向份为同类的两份和另一类的一份，$B'=\eta'(1+y)Z^{f_1}+\eta''Z^{f_2}$，$y$ 为奇根，可以是 1。$B'B'^*$ 恰有一个正位移项。

* $k_A=4$：四类 $e_1<e_2<e_3<e_4$，次大的位移是 $e_4-e_2$ 与 $e_3-e_1$ 中的较大者，它的系数是一个或两个奇根之和，不为零。连同最大位移已有两个正位移项，矛盾。
* $k_A=3$：类大小为 $2,1,1$，须成等差且公差项为零，$\alpha_2\bar\alpha_1+\alpha_3\bar\alpha_2=0$。两份类居中时，记其系数 $\eta(1+x)$，约去 $1+x$ 后是两个奇根之和为零，矛盾。两份类在一端时得 $1+\bar x+\rho=0$，$\rho$ 为奇根，由 (F0)，$x\in\{\omega,\omega^2\}$，该类系数模为 1。于是 (P1) 给出 $|1+y|^2=2$，$y+\bar y=0$，奇根做不到。
* $k_A=2$，类大小 $3,1$：正位移项给出 $\zeta_1+\zeta_2+\zeta_3=\rho(1+y')$，$\rho,y'$ 为奇根。这是三个奇根与两个偶阶根的消失和。由 (F3)，正五边形奇偶性不符。正三角形加相反对时，相反对须一奇一偶，余下两奇一偶不成正三角形。矛盾。
* $k_A=2$，类大小 $2,2$：系数为 $\alpha_i=\eta_i(1+x_i)$。由 (P1) 和正位移项的模，对每个 $\gamma$ 有 $\{|\gamma\alpha_1|,|\gamma\alpha_2|\}=\{|\gamma\beta_1|,1\}$。$|\gamma\alpha_i|=1$ 等价于 $x_i$ 是三阶的，与 $\gamma$ 无关。不妨 $x_1$ 三阶，$\alpha_1=-\eta_1x_1^2$。于是 $|\gamma\alpha_2|=|\gamma\beta_1|$，$y=x_2^{\pm1}$，$\bar\alpha_2$ 与 $\beta_1$、$\bar\beta_1$ 各差一个奇根因子。正位移项 $\alpha_1\bar\alpha_2$ 或其共轭等于 $\beta_1\bar\beta_2$ 或 $\beta_2\bar\beta_1$，约去后得 $-1$ 是奇根，矛盾。$\square$

**排除第 2 条。** 由 (c)，须有同手性的两份之比为 $\omega^{\pm1}$。正五边形内部的比在 $\mu_5$ 中，$u$ 与五边形各份不同类。故第 2 条不出现。

### 3.4 轴的确定

由命题 3.2，换原型为 $\tau$ 所在的那份后，保向份为 $1,\omega,\omega^2,u,v$，反向份为 $c\bar u,c\bar v$。这里换原型把保向的 $u_i$ 乘以 $\bar\tau$，反向的乘以 $\tau$，形式不变。记 $p=[u],q=[v],k=[c]$。若 $p=q=0$，两种手性各自同类，$H$ 有限。故 $(p,q)\ne(0,0)$。

对 $s\equiv3\pmod6$，令 $E_s=u^sZ^p+v^sZ^q$，则
```math
  A_s=3+E_s,\qquad B_s=c^sZ^kE_s^*,\qquad \Delta_s=3Y_s,\qquad Y_s:=3+E_s+E_s^* ,
```
(3.2) 化为
```math
          Y_s\ \mid\ c^sZ^kE_s^*-E_s .                           \tag{3.3}
```

**第一步：$k=p+q$。** 取 $s=s_0$ 并作用 $\varphi$。记 $U=Z^p,V=Z^q$，$Y=3+U+U^{-1}+V+V^{-1}$，(3.3) 成为
```math
   Y\ \mid\ (U^{-1}+V^{-1})(Z^k-UV).
```
$Y$ 不是单项式，在复环面上有零点。在零点处 $U+V\ne0$，否则 $Y=3$。假如 $t=k-p-q\ne0$，则 $Y$ 的零点集含于 $\{Z^t=1\}$，后者是有限个形如 $\{Z^{t_0}=\epsilon\}$ 的不可约超曲面的并，$t_0$ 为 $t$ 方向的本原向量，$\epsilon$ 为单位根。于是 $Y$ 差一个单位是若干 $Z^{t_0}-\epsilon$ 的乘积，$p=it_0,q=jt_0$，且对 $x=Z^{t_0}$，
```math
     x^{\max(|i|,|j|)}\bigl(3+x^i+x^{-i}+x^j+x^{-j}\bigr)
```
是整系数多项式 $g(x)$，首项系数 $c_0$ 为 1 或 2，后者出现在 $|i|=|j|$ 时，且 $g/c_0$ 的根全是单位根。$g/c_0$ 的系数是有理的代数整数，故为整数，它是分圆多项式之积。$g(1)=7$ 迫使 $c_0=1$，且乘积中含某个 $\Phi_{7^h}$，$h\ge1$。取其一根 $x_0$，对它的全部共轭求和，$x_0^i+x_0^{-i}$ 的迹只能是 $2\varphi(7^h)$、$-\varphi(7^h)/3$ 或 0，两项之和不会等于 $-3\varphi(7^h)$，矛盾。故 $k=p+q$，$c=\zeta uv$，$\zeta\in\mu_f$。反向两份为 $\zeta v,\zeta u$。

**第二步：$\zeta^3=1$。** 现在 $B_s=\zeta^sE_s$，(3.3) 成为 $Y_s\mid(\zeta^s-1)E_s$。取 $s=3$。$E_3\ne0$，因为 $p=q$ 时 $u/v$ 是奇根。假如 $\zeta^3\ne1$，则 $Y_3\mid E_3$，取星号 $Y_3\mid E_3^*$，于是 $Y_3\mid Y_3-3$，$Y_3$ 是非零常数，$E_3+E_3^*$ 是常数。由 $(p,q)\ne(0,0)$，非常数的单项式要相消，只能 $p=q\ne0$ 且 $u^3+v^3=0$，或 $p=-q\ne0$ 且 $u^3+\bar v^3=0$。前者已排除。后者即 $(uv)^3=-1$，但 $[uv]=0$，$uv$ 是奇根，矛盾。故 $\zeta\in\mu_3$。

$\zeta\sigma$ 仍是轴平行于 $T$ 某边的反射。把它重新记作 $\sigma$，反向两份的线性部分就是 $v\sigma,u\sigma$。这证明了定理 2：

```math
   1,\ \omega,\ \omega^2,\qquad u,\ v,\qquad u\sigma,\ v\sigma .          \tag{3.4}
```

**反过来，(3.4) 满足本节用到的全部条件。** 这时对每个奇数 $s$ 有 $B_s=E_s$，$A_s=3[3\mid s]+E_s$。$3\nmid s$ 时 $\Delta_s=0$，(E1) 只要求 $L_s+L_s^*=0$。$3\mid s$ 时 $X=\kappa_s/3$ 是 (E1) 在陪集 0 上的解。即取 $L_s(P)=L_s(T)/3$（$3\mid s$）并让 $P$ 与 $\sigma P$ 的 Hadwiger 量相消即可。条件 (c) 由三份旋转满足。所以定理 2 的结论不能再用这些条件加强。

### 3.5 复核

[edge_search.py](edge_search.py) 在秩 1、挠部分为 $\mu_f$ 的模型中独立检验第 3.3、3.4 小节，$f$ 为 3 的奇数倍。它枚举保向份多于反向份、保向类在 $[0,W]$、反向类在 $[-W,W]$ 的全部七元重集，原型取在最低的保向类中。检验的条件是 (a)，全部 $s\equiv3\pmod 6$ 的 (b)，(c)，以及 $H$ 无限且 $\sigma\in G$。其中 (b) 只依赖 $s\bmod f$，在 $\mathbb Q(\zeta_f)$ 上用精确运算判定整除。最后核对幸存者是否具有 (3.4) 的形状。

| $f$ | $W$ | 重集数 | 通过 (a) 与群条件 | 幸存 | 不符 (3.4) |
|---:|---:|---:|---:|---:|---:|
| 3 | 6 | 29239210 | 7965 | 864 | 0 |
| 9 | 5 | 7028466984 | 107244 | 5562 | 0 |
| 15 | 3 | 11622152185 | 155520 | 6570 | 0 |
| 21 | 2 | 13694684640 | 186795 | 7434 | 0 |
| 27 | 1 | 4229920926 | 86427 | 3969 | 0 |

较小的 $W$ 也都算过，同样没有例外。$f=15$ 的窗口包含命题 3.2 第 2 条的正五边形构型，它由 (c) 排除。这只是对证明的抽查，不构成证明的一部分。

早期的单变量搜索 [laurent_search.py](laurent_search.py) 只检验 (3.1) 的无挠形式。$\eta=1$ 时窗口 6 内没有非单项解，与引理 3.1 一致。$\eta=-1$ 时窗口 6 内有 189 个非单项解，其中 6 个连移位后配对相消的形式都不是，例如 $\tilde A=1+Z+Z^3+Z^4,\ \tilde B=Z+Z^2+Z^5$。这说明仅凭 (3.1) 得不到 3+2+2，条件 (a) 不可少。

## 4. 有限群的四个必要条件

本节设 $G$ 有限，$G=D_m$，$H=\mu_m$，$\xi=e^{2\pi\mathrm i/m}$。仍取 $G$ 中一个反射的轴为实轴，于是全体 $u_i\in\mu_m$。对 $j\in\mathbb Z/m$ 记
```math
  A_j=\sum_{\text{保向}}u_i^j,\qquad B_j=\sum_{\text{反向}}u_i^j,\qquad \Delta_j=|A_j|^2-|B_j|^2 ,
```
保向与反向份数为 $a,b$，$\Delta_0=7(a-b)\ne0$。记 $C_\pm=\{g\in G:gT=\pm T\}$。

**轴型。** 设 $3\mid m$。若 $G$ 含 $T$ 的中线反射，称为中线型，取该中线为实轴。若 $m$ 为奇数且 $G$ 含轴平行于 $T$ 某边的反射，称为沿边型，取该轴为实轴。其余称为偏轴型，这时 $G$ 中没有反射保持 $T$ 三条边的方向集合。$m$ 为偶数时沿边反射乘 $-1$ 就是中线反射，归入中线型。保持边方向集合的正交变换恰是 $C_+\cup C_-$ 的元素。若 $3\nmid m$，由[对称伙伴定理](../../triangle_more/result/partners.md)，$G$ 含中线反射，只有中线型。

**端点矩阵。** 如[偏转三轴归约第 1 节](../reflect3/rank.md)和[保向有限阶篇](../finite.md)，取包含全部顶点、平移及其 $G$ 像的有限生成加法群 $L$，令
```math
   M_{h,g}=\sum_{i:\,ha_i=g}X^{ht_i}\in\mathbb Z[L]\qquad(h,g\in G),\qquad D=\det M ,
```
$a_i,t_i$ 为第 $i$ 个运动的线性部分和平移。$M(1)$ 是右乘 $\theta=\sum_ia_i$ 在 $\mathbb Z[G]$ 上的矩阵，按 $\mu_m$ 的字符分成 $m$ 个二阶块，$D(1)=\prod_{j}\Delta_j$。对 $T$ 的每条边，端点计数给出整系数列 $F$ 使
```math
        MF=\pm(X^{q}-X^{p})\,(e_+-X^{s}e_-),                         \tag{4.1}
```
$p,q$ 为该边端点，$s=-p-q$ 为第三顶点，$e_\pm$ 为 $C_\pm$ 的指示列。

记 $s_7$ 为 $M(1)$ 模 7 的零空间维数，$\varphi$ 为 Euler 函数。称频率 $j$ 为目标频率，若 $3\mid m$ 时 $3\mid j$，且 $m$ 为偶数时 $j$ 为奇数。

**命题 4.1。** 七等分存在时，以下条件成立。

* **N1。** 若 $m$ 为奇数且轴型为中线型或偏轴型，则 $D(1)=0$。其余情形，$D(1)=0$ 或 $7^{\delta}\mid D(1)$，其中 $\delta$ 在偶数阶中线型为 $m/2$，偶数阶偏轴型为 $m$，沿边型为 $m$。
* **N2。** 设 $j$ 为目标频率。偏轴型必有 $\Delta_j\ne0$。中线型若 $\Delta_j=0$，则 $A_j=\overline{B_j}\ne0$。沿边型若 $\Delta_j=0$，则 $A_j=-\overline{B_j}\ne0$。
* **N3。** $s_7\ge r$，其中 $3\nmid m$ 时 $r=\varphi(m)$；$3\mid m$ 时，沿边型或 $m$ 为偶数取 $r=\varphi(m)/2$，其余取 $r=\varphi(m)$。奇数阶偏轴型若边向量 $e$ 满足 $\bar e/e\notin\mathbb Q(\xi)$，可取 $r=2\varphi(m)$。
* **N4。** 有两份 $i\ne i'$ 使 $a_{i'}a_i^{-1}\in C_+\setminus\{1\}$。

**证明。** N4 是对称伙伴定理。

N1。设 $D\ne0$。令 $U=M^{-1}e_+$，$V=M^{-1}e_-$。由 (4.1)，$(X^q-X^p)(U-X^sV)$ 对三条边都是整系数列。若 $C_-=\varnothing$，则 $V=0$，三个两两互素的二项式乘 $U$ 都整，故 $U$ 整。$M(1)$ 每列之和为 7，取 $X=1$ 并求分量和得 $7\sum U(1)=|C_+|$，而 $|C_+|\in\{1,2,3,6\}$，矛盾。$m$ 为奇数的中线型和偏轴型正是 $C_-=\varnothing$ 的情形，故 $D\equiv0$。其余情形设 $D(1)\ne0$。如[保向有限阶篇](../finite.md)第一、二节，消去后 $U,V$ 各分量的既约分母整除三条边二项式之积，也整除 $D$，其不可约因子形如 $\Phi_n(X^{\lambda})$，$\lambda$ 为某条边方向上的本原元，$n>1$。$\sum U(1)=|C_+|/7$ 迫使某个 $\Phi_{7^h}(X^{\lambda})$ 整除 $D$。$D$ 在 $X^v\mapsto X^{gv}$（$g\in G$）下不变，因为这只是同时置换 $M$ 的行与列。所以该因子在 $G$ 轨道中每条直线上的像都整除 $D$，不同直线的因子互素，各自在 1 处取值 7。轨道中的直线条数至少为表中的 $\delta$。

N2。有限群时 $\Lambda_H=0$，$A_s,B_s$ 是只依赖 $s\bmod m$ 的常数。取奇数 $s\equiv j\pmod m$ 且 $3\mid s$，目标频率恰是这样的 $s$ 存在的 $j$。若 $\nu^2$ 不是单位根，定理 1 给出 $\Delta_j\ne0$。若 $\nu^2$ 是单位根，则 $z=0$，(E1) 在类 0 上是 $A_jX+B_j\bar X=c_s\nu^s$，$X\in\mathbb C$。$\Delta_j=0$ 时可解当且仅当 $A_j=\overline{B_j}\nu^{2s}\ne0$。中线型 $\nu\in\pm\mu_3$，$\nu^{2s}=1$。沿边型 $\nu\in\pm\mathrm i\mu_3$，$\nu^{2s}=-1$。偏轴型中 $s$ 可换成 $s+\operatorname{lcm}(m,6)$，于是 $\nu^{2\operatorname{lcm}(m,6)}=1$，$\nu^2\in\pm\mu_m$，$x\mapsto\pm\nu^2\bar x$ 中有一个属于 $G$，它是中线反射或沿边反射，与偏轴型矛盾。

N3。这是[局部维数障碍](../incidence.md)和[偏轴命题 1](../reflect3/tilt.md)的论证。对左核元 $y$ 和每个 $h\in G$，(4.1) 给出 $(X^{hq}-X^{hp})(S_h(y)-X^{hs}S_{-h}(y))=0$，$S_{\pm h}$ 为 $y$ 在 $hC_\pm$ 上的分量和。在 $(7,X-1,y-\mathbf 1)$ 处局部化后 $S_h(y)$ 是单位，因为 $|C_+|$ 与 7 互素。于是对每个 $h$，三条边向量 $e_k$ 中至少有一条满足 $X^{he_k}=1$，当 $C_-=\varnothing$ 时三条都满足。选出的向量连同其 $120^\circ$ 旋转像张成 $\langle he_k\rangle_{\mathbb Q}$，后者在 $3\mid m$ 时维数至少为 $\varphi(m)$，在 $3\nmid m$ 时为 $2\varphi(m)$。所以选出向量的秩 $r$ 至少为该维数的一半，$C_-=\varnothing$ 时至少为该维数。维数比较给出 $s_7\ge r$。$\square$

这四个条件在换原型和保持轴型的群自同构下不变。自同构由 $\xi\mapsto\xi^t$（$t$ 与 $m$ 互素）和实轴的更换生成：偏轴型可换成 $G$ 中任一反射的轴，中线型和沿边型换成另两条同类的轴。

## 5. 主族通过全部一阶条件

**定理 3。** 设 $m$ 为奇数，$3\mid m$，$u,v\in\mu_m$，$\sigma'=\xi^c\,\mathrm{conj}$。朝向 (0.1) 在三种轴型下都满足 N1 至 N4。更精确地，

1. $3\nmid j$ 时 $\Delta_j=0$，特别地 $D(1)=0$；
2. $3\mid j$ 时 $\Delta_j=9+6\operatorname{Re}(u^j+v^j)\ne0$；
3. $s_7\ge 2m/3+1>\varphi(m)$。

**证明。** 反向两份为 $x\mapsto\xi^c\overline{ux}$ 和 $x\mapsto\xi^c\overline{vx}$。记 $E_j=u^j+v^j$，则
```math
   A_j=3[3\mid j]+E_j,\qquad B_j=\xi^{jc}\overline{E_j}.
```
(1) 显然。(2) 若 $9+6\operatorname{Re}E_j=0$，记 $t=2\operatorname{Re}u^j$，$w=2\operatorname{Re}v^j$，则 $t+w=-3$。对 $\mathbb Q(\xi)$ 的任一自同构 $\gamma$，$\gamma t+\gamma w=-3$ 且 $\gamma w\ge-2$，故 $\gamma t\le-1$。代数整数 $t+2=|1+u^j|^2$ 的全部共轭落在 $[0,1]$ 中，范数为 0 或 1。范数为 0 时 $u^j=-1$，范数为 1 时 $t=-1$，$w=-2$，$v^j=-1$。奇数阶群中没有 $-1$。

(3) 在 $\mathbb F_7[G]$ 中 $\theta=N+(1+\sigma')(u+v)$，$N=1+\omega+\omega^2$ 与反射交换，故是中心元。令 $I=\{x:xN=0\}$，它是双边理想，维数 $4m/3$。对 $x\in I$，$x(1-\sigma')\theta=x(1-\sigma')N+x(1-\sigma')(1+\sigma')(u+v)=0$。右乘 $\sigma'$ 在 $I$ 上的特征值 $\pm1$ 各占一半，所以 $I(1-\sigma')$ 的维数为 $2m/3$，含于右乘 $\theta$ 的核。全体群元之和也在核中，且不在 $I$ 中。最后 $\varphi(m)\le 2m/3$。

于是 N1 成立。N2 中目标频率处 $\Delta_j\ne0$，三种轴型的要求都满足。N3 由 (3) 得到。N4 由 $1,\omega$ 两份满足。$\square$

所以对任何奇数 $m$，主族在一阶层面都可行，要排除它必须用到位置信息。$m=3$ 时主族就是[偏转三轴归约](../reflect3/rank.md)的式 (1)，那里先用端点矩阵的秩条件确定三份居中，再靠几何排除。定理 2 表明，无半转的无限角群也只剩主族的一个子族。

## 6. 有限奇数阶群的普查

### 6.1 程序

[census.cpp](census.cpp) 对给定的 $m$ 和轴型，枚举 $D_m$ 的全部含恒等元、且两种手性都出现的七元重集，保留满足 N1 至 N4 并生成整个 $D_m$ 的重集。恒等元代表原型。其中 N3 取命题 4.1 中不含 $2\varphi(m)$ 的门槛。

* 程序不凭浮点比较丢弃候选。$|\Delta_j|<10^{-7}$ 时，再在若干个模 $m$ 余 1、大于 $2^{60}$ 的素数下计算 $\Delta_j$。有一处非零就确实非零。全部为零时，$\Delta_j$ 在 $\mathbb Q(\xi)$ 中的范数被这些素数整除，而范数的绝对值不超过 $\Delta_j^2\cdot36^{\varphi(m)-2}$，素数个数取得足以推出范数为零。$A_j=0$ 的判定同理。程序输出遇到的极小非零值的次数。偏轴型 $m=81,87,99,105$ 的运行中它不为零，见第 6.3 小节，其余各次运行都是 0。
* $D(1)$ 的 7 进赋值由各 Galois 轨道的范数算出，范数用两个素数重建。超出范围的候选记作未定并保留。
* $s_7$ 用 $\mathbb F_7[x]/(x^m-1)$ 上二阶矩阵的不变因子计算，另有直接消元的版本，设环境变量 `T7_CHECK` 时逐个比对。
* [run_census.sh](run_census.sh) 按第二个元素把枚举分成 $2m$ 段并行运行。

[census_post.py](census_post.py) 只用 Python 标准库。它把幸存重集按换原型和保持轴型的自同构分类，检查每个类的轨道都落在幸存集内，再对每个类的代表用整数运算重新检验四个条件：$\Delta_j=0$ 用模分圆多项式的精确运算判定，$s_7$ 和 $D(1)$ 用 $2m$ 阶整数矩阵直接计算。未定候选也在这里精确判定。标签 `3+2+2` 表示主族，`3+4same` 表示三份互差 $120^\circ$ 而另四份手性相同，其余为 `other`。各类的代表、轨道大小和不变量在 [results](results/) 中。

### 6.2 结果

奇数阶且 $3\mid m$ 的情形如下。每种轴型的三列依次是幸存重集的个数、类的个数、非主族的类的个数，空格表示没有计算。最后两列是偏轴型各类的 $s_7$ 的范围和 $2\varphi(m)$。各次运行的未定候选都是 0 个，各类的轨道都落在幸存集内，代表的精确复核全部通过。

| $m$ | 偏轴：重集 | 类 | 非主族 | 中线：重集 | 类 | 非主族 | 沿边：重集 | 类 | 非主族 | 偏轴 $s_7$ | $2\varphi(m)$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|
| 3 | 27 | 2 | 0 | 27 | 2 | 0 | 37 | 3 | 1 | 3 | 4 |
| 9 | 729 | 4 | 0 | 729 | 11 | 0 | 729 | 11 | 0 | 7 | 12 |
| 15 | 3900 | 9 | 1 | 3942 | 40 | 4 | 3900 | 39 | 3 | 9 至 11 | 16 |
| 21 | 12159 | 11 | 1 | 12159 | 71 | 7 | 192969 | 1051 | 987 | 14 至 16 | 24 |
| 27 | 20169 | 10 | 0 | 20169 | 86 | 0 | 20169 | 86 | 0 | 19 | 36 |
| 33 | 41085 | 14 | 0 | 41085 | 144 | 0 | 41085 | 144 | 0 | 23 | 40 |
| 39 | 69966 | 17 | 1 | 75006 | 211 | 15 | 69966 | 201 | 5 | 25 至 27 | 48 |
| 45 | 90180 | 20 | 0 | 90306 | 283 | 1 | 90180 | 282 | 0 | 31 | 48 |
| 51 | 153000 | 20 | 0 | 153000 | 324 | 0 | 153000 | 324 | 0 | 35 | 64 |
| 57 | 213921 | 22 | 0 | 213921 | 400 | 0 | 213921 | 400 | 0 | 39 | 72 |
| 63 | 252882 | 26 | 0 | 252882 | 520 | 0 | 252882 | 520 | 0 | 44 | 72 |
| 69 | 380259 | 26 | 0 |  |  |  |  |  |  | 47 | 88 |
| 75 | 470250 | 32 | 0 |  |  |  |  |  |  | 51 至 55 | 80 |
| 81 | 548937 | 28 | 0 |  |  |  |  |  |  | 55 | 108 |
| 87 | 763686 | 32 | 0 |  |  |  |  |  |  | 59 | 112 |
| 93 | 933255 | 34 | 0 |  |  |  |  |  |  | 63 | 120 |
| 99 | 994950 | 38 | 0 |  |  |  |  |  |  | 67 | 120 |
| 105 | 1272180 | 53 | 1 |  |  |  |  |  |  | 54 至 72 | 96 |

非主族类的代表如下。`rot[...]` 是各保向份 $x\mapsto\xi^kx$ 的指数，`refl[...]` 是各反向份 $x\mapsto\xi^k\bar x$ 的指数。$m=21$ 沿边型的 987 个类没有列出。

| $m$ | 轴型 | 非主族类的代表 |
|---:|---|---|
| 3 | 沿边 | `rot[0 0 0 1] refl[0 1 2]` |
| 15 | 沿边 | `rot[0 1 6 10] refl[0 3 9]`；`rot[0 1 6 10] refl[0 6 12]`；`rot[0 1 6 10] refl[1 7 13]` |
| 15 | 中线 | `rot[0 1 3 6 9 12] refl[4]`；`rot[0 1 6 10] refl[0 3 9]`；`rot[0 1 6 10] refl[0 6 12]`；`rot[0 1 6 10] refl[1 7 13]` |
| 15 | 偏轴 | `rot[0 1 6 10] refl[0 3 9]` |
| 21 | 中线 | `rot[0 1 7 13] refl[0 4 11]`；`rot[0 1 7 13] refl[0 4 14]`；`rot[0 1 7 13] refl[1 5 12]`；`rot[0 1 7 13] refl[1 5 15]`；`rot[0 1 7 13] refl[1 8 18]`；`rot[0 1 7 13] refl[1 11 18]`；`rot[0 1 7 13] refl[2 9 19]` |
| 21 | 偏轴 | `rot[0 1 7 13] refl[0 4 11]` |
| 39 | 沿边 | `rot[0 0 13] refl[0 3 9 27]`；`rot[0 0 13] refl[0 3 12 18]`；`rot[0 0 13] refl[1 4 10 28]`；`rot[0 0 13] refl[1 4 25 31]`；`rot[0 0 13] refl[1 7 16 19]` |
| 39 | 中线 | `rot[0 0 13] refl[0 3 9 27]`；`rot[0 0 13] refl[0 3 12 18]`；`rot[0 0 13] refl[1 4 10 28]`；`rot[0 0 13] refl[1 4 25 31]`；`rot[0 0 13] refl[1 7 16 19]`；`rot[0 1 15] refl[0 3 9 24]`；`rot[0 1 15] refl[0 3 18 33]`；`rot[0 1 15] refl[0 6 9 24]`；`rot[0 1 15] refl[0 6 21 36]`；`rot[0 1 15] refl[0 15 30 33]`；`rot[0 1 15] refl[0 15 30 36]`；`rot[0 1 15] refl[1 4 10 25]`；`rot[0 1 15] refl[1 16 19 25]`；`rot[0 1 15] refl[1 16 22 25]`；`rot[0 1 15] refl[2 17 32 38]` |
| 39 | 偏轴 | `rot[0 0 13] refl[0 3 9 27]` |
| 45 | 中线 | `rot[0 1 9 18 27 36] refl[14]` |
| 105 | 偏轴 | `rot[0 7 28 70] refl[0 15 45]` |

偶数阶和不含三阶旋转的情形只算了下面几个。$m=7$ 的中线型没有幸存者。

| $m$ | 轴型 | 重集 | 类 | $s_7$ |
|---:|---|---:|---:|---|
| 5 | 中线 | 6 | 1 | 5 |
| 6 | 中线 | 3014 | 118 | 3 至 7 |
| 6 | 偏轴 | 2454 | 53 | 3 至 7 |
| 10 | 中线 | 1403 | 64 | 5 至 9 |
| 12 | 中线 | 120354 | 1930 | 3 至 13 |
| 12 | 偏轴 | 106146 | 474 | 3 至 13 |
| 14 | 中线 | 24034 | 608 | 6 |
| 20 | 中线 | 2508 | 57 | 9 至 17 |
| 40 | 中线 | 6540 | 76 | 17 至 33 |
| 50 | 中线 | 5908 | 43 | 21 至 41 |

### 6.3 说明

* 表中凡通过四个条件的类都列入，没有再作别的筛选。零星类是否真能排除，本篇没有处理。第二张表列出非主族类的代表，$m=21$ 沿边型的 987 个非主族类没有列出，见 [results/classes_m21_edge.txt](results/classes_m21_edge.txt)。$m=3$ 沿边型的非主族类是 `3+4same`，属于旧稿已排除的六阶群情形。
* $m=39$ 的零星类 $\{1,1,\omega\}\cup\{S,\xi^3S,\xi^9S,\xi^{27}S\}$ 来自模 13 的差集 $\{0,1,3,9\}$。$m=15$ 和 $m=45$ 的中线型各有一类含正五边形 $\{1,\xi^{m/5},\dots\}$，与[偶数阶篇](../../triangle_more/result/reflect/even.md)中 $P,SP$ 加正五边形的结构同源。
* 奇数阶偏轴型中 $s_7$ 的最大值都小于 $2\varphi(m)$。由 N3 的最后一句，在表中的范围内偏轴型必有 $\bar e/e\in\mathbb Q(\xi)$，即反射轴相对于 $T$ 的方向在分圆域内。
* $m=105$ 偏轴型的零星类是保向四份 $1,\xi^{7},\xi^{28},\xi^{70}$ 加反向三份 $S,\xi^{15}S,\xi^{45}S$。保向份在 $\mu_{15}$ 中，反向份的指数来自模 7 的差集 $\{0,1,3\}$。
* $7\mid m$ 时模 7 的条件 N3 变弱。$m=21$ 的沿边型留下 1051 类，其中主族 64 类。$m=63$ 没有出现这种情况。
* 偏轴型 $m=81,87,99,105$ 的运行分别遇到 30618、68208、71280、255780 个绝对值小于 $10^{-7}$ 而不为零的 $\Delta_j$。只凭浮点阈值会把这些频率误判为奇异，程序用模素数的计算把它们判为非零。
* 偶数阶和不含三阶旋转的情形只作了少量计算，列在最后一张表中，仅供参考。

## 7. 本质遗留型

### 7.1 表述

综合定理 2、定理 3 和第 6 节的普查，不含半转时一阶方法留下的是主族：
```math
   P,\quad \omega P+t_1,\quad \omega^2P+t_2,\qquad uP+t_3,\quad vP+t_4,\qquad \sigma'(vP)+t_5,\quad \sigma'(uP)+t_6 ,   \tag{7.1}
```
$u,v$ 是任意旋转，$\sigma'$ 是任意线性反射，$t_i$ 是任意平移。$u,v\in\mu_3$ 的情形已由六阶群的系列稿排除。那里分两步。

* **位置。** [偏转三轴归约](../reflect3/rank.md)用端点矩阵的秩条件和一次矩，证明三份绕 $T$ 的中心互为旋转像，后四份是关于过中心的同一条轴的两对镜像。
* **几何。** [后续各篇](../next/README.md)在重心坐标下分型排除。

本节对定理 2 的无限情形完成位置一步，即定理 4，条件是 $u/v$ 不是单位根，且 $u,v,uv$ 都不属于 $\mu_3$。几何一步没有做，第 7.5 小节末尾和第 7.6 小节只有部分限制。有限奇数阶的主族两步都没有做：位置一步的端点矩阵是 $2m$ 阶的，秩条件的子式随 $m$ 增多，[rank.py](../reflect3/rank.py) 的有限分类不能直接套用。

以下记七个运动为 $g_0,\dots,g_6$，$g_0$ 为恒等，线性部分依次为 $1,\omega,\omega^2,u,v,u\sigma,v\sigma$，平移为 $t_i$，$t_0=0$。在 (7.1) 中取 $\sigma'=uv\sigma$ 就是这个次序。实轴为 $\sigma$ 的轴，$p=[u]$，$q=[v]$。$T$ 的中心记作 $o$，绕 $o$ 转 $120^\circ$ 的旋转记作 $r$。多边形并的边界指它作为点集的边界，边的外法向背向该集合。对整数 $k$ 记
```math
   E_k=u^kZ^p+v^kZ^q,\qquad Y_k=3+E_k+E_k^* ,
```
与第 3.4 小节一致。本节的 $\tau$、$D$、$U$、$W$、$M$ 另有所指，与第 3、4 节的同名记号无关。第 7.5 小节最后一条和第 7.6 小节临时引入的记号，如 $\delta$、$a$、$b$、$c$、$w$、$z$、$F$、$A$、$B$、$\Delta$、$I$、$\Pi_k$，只在引入处的论证内有效，与别处的同名记号无关。

### 7.2 有向边长

对单位向量 $n$ 记 $d_Q(n)=\ell_Q(n)-\ell_Q(-n)$。

**引理 7.1。** 在 (3.4) 中，对每个单位向量 $n$，

1. $d_P(n)+d_P(\omega n)+d_P(\omega^2n)=d_T(n)$；
2. $d_P(\bar n)=-d_P(n)$。

即 $P,\omega P,\omega^2P$ 三份的有向边长之和已等于 $T$ 的，而 $uP$ 与 $u\sigma P$ 的有向边长处处相消，$vP$ 与 $v\sigma P$ 也是。

**证明。** 设 $s\equiv3\pmod6$。第 3.4 小节已得 $A_s=3+E_s$，$B_s=E_s$，$\Delta_s=3Y_s$。$Y_s\ne0$：$p,q$ 都不为零时它的常数项是 3，$p=0$ 时常数项是 $3+2\operatorname{Re}u^s\ge1$，$q=0$ 时同理。(E1) 在陪集 0 上是 $(3+E_s)X+E_sX^*=\kappa_s$，有解 $X=\kappa_s/3$。齐次方程连同其星号的系数行列式为 $\Delta_s$，故解唯一。在其余陪集上右端为零，同理只有零解。所以 $L_s(P)=L_s(T)/3=a\nu^s$，这是纯虚常数，$L_s(P)^*=-L_s(P)$。

设 $s$ 为奇数且 $3\nmid s$。这时 $A_s=B_s=E_s$，(E1) 是 $E_s(L_s+L_s^*)=0$。$E_s\ne0$，因为 $p=q$ 时 $u/v$ 是奇根，$(u/v)^s\ne-1$。故 $L_s(P)^*=-L_s(P)$。

于是对每个奇数 $s$ 都有 $L_s(P)+L_s(P)^*=0$。$n$ 属于类 $-e$ 当且仅当 $\bar n$ 属于类 $e$，又 $\ell(n)n^s+\ell(-n)(-n)^s=d(n)n^s$，所以这个等式在 $Z^e$ 处的系数是
```math
    \tfrac12\sum_{n\in e}\bigl(d_P(n)+d_P(\bar n)\bigr)n^s=0 .
```
取偶数 $N$，$6\mid N$，使类 $e$ 中出现的法向都在某个 $n_0\mu_N$ 中。$n_0\mu_N$ 上的函数 $f$ 由 $N$ 个系数 $\sum_nf(n)n^s$（$s$ 模 $N$）确定，奇函数在偶数 $s$ 处的系数为零，所以奇函数由全部奇数 $s$ 的系数确定。$d_P(n)+d_P(\bar n)$ 是奇函数，故恒为零，这是 (2)。再有 $d_{u\sigma P}(n)=d_P(\overline{\bar un})=-d_P(\bar un)=-d_{uP}(n)$。

对 $3\mid s$ 的奇数 $s$，
```math
   \sum_n\bigl(d_P(n)+d_P(\omega n)+d_P(\omega^2n)\bigr)n^sZ^{[n]}=6L_s(P)=2L_s(T)=\sum_nd_T(n)n^sZ^{[n]} .
```
两边的函数都是奇函数且在乘 $\omega$ 下不变。这样的函数在偶数 $s$ 和 $3\nmid s$ 处的系数都为零，所以由 $s\equiv3\pmod6$ 的全部系数确定。这是 (1)。$\square$

### 7.3 极端类上的镜像对应

令 $\Sigma\subset\Lambda$ 为 $P$ 各边外法向的类的集合，$\partial_eP$ 为外法向属于类 $e$ 的各边之并。由引理 7.1(1)，$P$ 有类 0 的边，$0\in\Sigma$。

**引理 7.2。** 在 (3.4) 中设 $p\ne q$。

1. $\Sigma$ 在 $\Lambda\otimes\mathbb R$ 中的凸包关于原点对称。
2. 设加性映射 $\lambda:\Lambda\to\mathbb R$ 在所涉及的有限个类上取值互异，且 $\lambda(p)>\max(0,\lambda(q))$。令 $M=\max_\Sigma\lambda$，$\delta=\lambda(p)-\max(0,\lambda(q))$。则对每个满足 $\lambda(e)>M-\delta$ 的类 $e$，
```math
        g_3(\partial_eP)=g_5(\partial_{-e}P),
```
   两份在这些边的两侧。即 $g_5^{-1}g_3$ 把 $\partial_eP$ 映成 $\partial_{-e}P$。交换 $u,v$ 的角色有同样的结论。

**证明。** 保向运动 $x\mapsto\rho x+t$ 把类 $e$ 的边变成类 $e+[\rho]$ 的边，反向运动 $x\mapsto\rho\bar x+t$ 把它变成类 $[\rho]-e$ 的边。七份的边的类分别取自 $\Sigma$（三份）、$p+\Sigma$、$q+\Sigma$、$p-\Sigma$、$q-\Sigma$。落在 $\partial T$ 上的边属于类 0。一份的边若不在 $\partial T$ 上，另一侧由别的份的边盖住，外法向相反，类相同。因此一个非零类不能只出现在一份中。

取 (2) 中的 $\lambda$，记 $m_\lambda=\min_\Sigma\lambda$。$0\in\Sigma$，故 $M\ge0\ge m_\lambda$。设类 $c$ 满足 $\lambda(c)>\max(M,-m_\lambda)+\max(0,\lambda(q))$。三份要求 $c\in\Sigma$，$v$ 的两份要求 $c-q\in\Sigma$ 或 $q-c\in\Sigma$，都不成立。所以这样的类只出现在 $g_3P$（来自 $P$ 的类 $c-p$）和 $g_5P$（来自类 $p-c$）中。最大的类是 $p+e^*$ 或 $p-e_*$，$e^*,e_*$ 为 $\Sigma$ 中 $\lambda$ 的最大、最小点，视 $M$ 与 $-m_\lambda$ 的大小而定。它必须同时出现在两份中，故 $M=-m_\lambda$。交换 $u,v$ 后同理。对一般位置的 $\lambda$，$\lambda$ 与 $-\lambda$ 中总有一个满足 $\max(\lambda(p),\lambda(q))>0$，而结论 $M=-m_\lambda$ 在 $\lambda\mapsto-\lambda$ 下不变。于是 $\Sigma$ 的支撑函数是偶函数，(1) 成立。

现在 $M=-m_\lambda$。对 $\lambda(e)>M-\delta$，类 $c=p+e$ 满足上面的不等式，$g_3P$ 的类 $c$ 的边只能由 $g_5P$ 的边盖住，反之亦然。前者是 $g_3(\partial_eP)$，后者是 $g_5(\partial_{-e}P)$。$\square$

引理 7.2 只确定了 $\Sigma$ 的凸包表面附近的边。内部的类上四份与三份混在一起。

### 7.4 二阶矩

对多边形并 $Q$ 和奇数 $s$，令
```math
 N_s(Q)=\sum_{\text{边}}n^sZ^{[n]}\int\bar x\,ds,\qquad
 N'_s(Q)=\sum_{\text{边}}n^sZ^{[n]}\int x\,ds ,
```
求和取遍 $Q$ 的边，$n$ 为该边的单位外法向，积分沿该边对弧长进行。$N_1$ 就是[无限角群篇](../../triangle_more/result/reflect/infinity.md)第 1 节的 $N$。和 $L_s$ 一样，内部分界线两侧的贡献相消，所以 $\sum_iN_s(g_iP)=N_s(T)$，$N'_s$ 同理。对保向运动 $g:x\mapsto ux+t$，
```math
 N_s(gQ)=Z^{[u]}\bigl(u^{s-1}N_s(Q)+u^s\bar t\,L_s(Q)\bigr),\qquad
 N'_s(gQ)=Z^{[u]}\bigl(u^{s+1}N'_s(Q)+u^st\,L_s(Q)\bigr).
```
对反向运动 $g:x\mapsto u\bar x+t$，把右端的 $N_s(Q)$、$N'_s(Q)$、$L_s(Q)$ 换成它们的星号。

母图上的值如下。记 $\varrho$ 为 $T$ 的内切圆半径。第 $k$ 条边的外法向是 $\nu\omega^k$，中点是 $o+\varrho\nu\omega^k$，所以对奇数 $s$，
```math
 N_s(T)=a\nu^s\sum_{k=0}^{2}\omega^{ks}\bigl(\bar o+\varrho\bar\nu\omega^{-k}\bigr),\qquad
 N'_s(T)=a\nu^s\sum_{k=0}^{2}\omega^{ks}\bigl(o+\varrho\nu\omega^{k}\bigr).
```
于是 $3\mid s$ 时 $N_s(T)=3a\nu^s\bar o$。$s\equiv1\pmod 3$ 时 $N'_s(T)=0$，$N_s(T)=3a\varrho\nu^{s-1}=2|T|\nu^{s-1}$，特别地 $N_1(T)=2|T|$。

记
```math
  c_u=u(\bar t_3-\bar t_5),\qquad c_v=v(\bar t_4-\bar t_6),\qquad \gamma_0=\omega t_1+\omega^2t_2 .
```
直接计算，$g_5^{-1}g_3$ 是 $x\mapsto\bar x+c_u$，$g_6^{-1}g_4$ 是 $x\mapsto\bar x+c_v$。又 $g_1=r$ 且 $g_2=r^2$，当且仅当 $t_1=(1-\omega)o$ 且 $t_2=(1-\omega^2)o$，当且仅当 $\gamma_0=0$ 且 $t_1+t_2=3o$。

**引理 7.3。** 在 (3.4) 中，

1. 对每个 $s\equiv1\pmod6$，$L_s(P)\ne0$。
2. 对每个 $s\equiv1\pmod6$，$C_sE_{s+1}^*+C_s^*E_{s+1}=0$，其中 $C_s=\gamma_0+u^{s+1}\bar c_uZ^p+v^{s+1}\bar c_vZ^q$。
3. 对每个 $s\equiv3\pmod6$，存在 $S\in\mathbb C[\Lambda_H]$，$S^*=S$，使
```math
     E_{s-1}S=a\nu^s\bigl((3\bar o-\bar t_1-\bar t_2)-c_uu^{s-1}Z^p-c_vv^{s-1}Z^q\bigr).      \tag{7.2}
```

**证明。** 把 $L_s(P),N_s(P),N'_s(P)$ 简记为 $L_s,N_s,N'_s$。由引理 7.1 的证明，对每个奇数 $s$ 有 $L_s^*=-L_s$。

(1) 设 $s\equiv1\pmod6$，看 $N_s$ 的方程。三份的贡献是 $3N_s+(\omega\bar t_1+\omega^2\bar t_2)L_s$，后四份的贡献是
```math
   E_{s-1}(N_s+N_s^*)+(u^s\bar t_3Z^p+v^s\bar t_4Z^q)L_s+(u^s\bar t_5Z^p+v^s\bar t_6Z^q)L_s^* ,
```
右端是非零实数 $2|T|\nu^{s-1}$。设 $L_s=0$。平移项全部消失，方程在陪集 0 上成为 $(3+E_{s-1})X+E_{s-1}X^*=2|T|\nu^{s-1}$。取星号消元得 $3Y_{s-1}X=2|T|\nu^{s-1}(3+E_{s-1}^*-E_{s-1})$。于是 $Y_{s-1}\mid3+E_{s-1}^*-E_{s-1}$，取星号 $Y_{s-1}\mid3+E_{s-1}-E_{s-1}^*$，相加 $Y_{s-1}\mid6$，$Y_{s-1}$ 是单项式。它自伴，所以是常数，$E_{s-1}+E_{s-1}^*$ 也是常数。但 $p,q$ 不全为零，不妨设 $p\ne0$，$E_{s-1}+E_{s-1}^*$ 在 $Z^p$ 处的系数是 $u^{s-1}$，或 $q=p$ 时的 $u^{s-1}+v^{s-1}$，或 $q=-p$ 时的 $u^{s-1}+\bar v^{s-1}$。后两种情形中 $v/u$、$uv$ 分别是 $H$ 中的单位根，从而是奇根，它们的幂不等于 $-1$。所以这个系数不为零，矛盾。

(2) 设 $s\equiv1\pmod6$，看 $N'_s$ 的方程，右端为零。三份的贡献是 $(1+\omega^{s+1}+\omega^{2(s+1)})N'_s+\gamma_0L_s=\gamma_0L_s$。后四份的贡献是
```math
   E_{s+1}(N'_s+N_s'^*)+(u^st_3Z^p+v^st_4Z^q)L_s+(u^st_5Z^p+v^st_6Z^q)L_s^* .
```
用 $L_s^*=-L_s$ 和 $u(t_3-t_5)=u^2\bar c_u$，$v(t_4-t_6)=v^2\bar c_v$，得 $E_{s+1}(N'_s+N_s'^*)+C_sL_s=0$。取星号，$E_{s+1}^*(N'_s+N_s'^*)-C_s^*L_s=0$。消去 $N'_s+N_s'^*$，得 $(C_sE_{s+1}^*+C_s^*E_{s+1})L_s=0$，而 $L_s\ne0$。

(3) 设 $s\equiv3\pmod6$，看 $N_s$ 的方程。由引理 7.1 的证明，$L_s=a\nu^s$，$L_s^*=-a\nu^s$。三份的贡献是 $(1+\omega^{s-1}+\omega^{2(s-1)})N_s+(\bar t_1+\bar t_2)a\nu^s=(\bar t_1+\bar t_2)a\nu^s$。后四份的贡献是
```math
   E_{s-1}(N_s+N_s^*)+a\nu^s\bigl(u^s(\bar t_3-\bar t_5)Z^p+v^s(\bar t_4-\bar t_6)Z^q\bigr).
```
右端为 $3a\nu^s\bar o$。取 $S$ 为 $N_s+N_s^*$ 在陪集 0 上的分量。$\square$

### 7.5 位置定理

**定理 4。** 在 (3.4) 中设 $u/v$ 不是单位根，且 $u$、$v$、$uv$ 都不属于 $\mu_3$。则

1. $g_1=r$，$g_2=r^2$，即三份是 $P,rP,r^2P$；
2. $g_5=g_3\tau$，$g_6=g_4\tau$，其中 $\tau$ 是关于某条直线的反射，这条直线平行于 $\sigma$ 的轴，从而平行于 $T$ 的一条边；
3. $g_4=\Theta g_3\tau$，其中 $\Theta$ 是关于过 $o$ 的某条直线的反射，线性部分为 $uv\sigma$。

于是令 $D=P\cup\tau P$，$D_1=g_3D=g_3P\cup g_5P$，等分的形状是
```math
   T=P\cup rP\cup r^2P\cup D_1\cup\Theta D_1 ,\qquad \tau D=D .     \tag{7.3}
```
$\Theta$ 把 $g_3P$ 映成 $g_6P$，把 $g_5P$ 映成 $g_4P$。$u,v,u/v,uv$ 都不是单位根时定理的条件成立。条件之外只有 $u/v$ 是单位根、$u\in\mu_3$、$v\in\mu_3$、$uv\in\mu_3$ 四种情形。

**证明。** 定理的条件是：$p\ne q$；$p=0$ 时 $u\notin\mu_3$；$q=0$ 时 $v\notin\mu_3$；$q=-p$ 时 $uv\notin\mu_3$。$H$ 中的单位根都是奇根，奇根的六次幂等于 1 当且仅当它属于 $\mu_3$。

先证 (2) 和 $t_1+t_2=3o$。取 $s\equiv3\pmod6$，记 (7.2) 的右端为 $K$。$p\ne q$，所以 $E_{s-1}$ 恰有 $Z^p,Z^q$ 两项，$K$ 的指数含于 $\{0,p,q\}$。记 $\nabla=\operatorname{conv}\{0,p,q\}$。$p,q$ 中至少有一个是 $\nabla$ 的非零顶点：$q=0$ 时是 $p$，$p=0$ 时是 $q$；都不为零时，若 $p$ 在 0 与 $q$ 的连线段上则取 $q$，否则 $p$ 就是。(7.2) 在同时交换 $(u,p,c_u)$ 与 $(v,q,c_v)$ 下不变，不妨设这个顶点是 $p$。若 $K\ne0$，比较 Newton 多面体，$[p,q]+\mathcal N(S)=\mathcal N(K)\subset\nabla$。$S$ 自伴，故 $\mathcal N(S)$ 关于原点对称。若它有非零的顶点 $e$，则 $p+e$ 与 $p-e$ 都在 $\nabla$ 中，$p$ 是它们的中点，与 $p$ 是 $\nabla$ 的顶点矛盾。所以 $S$ 是常数，由自伴知它是实数。$K=0$ 时 $S=0$。两种情形都有 $K=S\,E_{s-1}$，$S$ 为实数。

若 $q\ne0$，则 $0,p,q$ 互异，比较系数得
```math
    t_1+t_2=3o,\qquad c_u=c_v=-\frac{S}{a\nu^s}.
```
若 $q=0$，比较 $Z^p$ 与 $Z^0$ 的系数得
```math
    c_u=-\frac{S}{a\nu^s},\qquad (c_v-c_u)\,v^{s-1}=3\bar o-\bar t_1-\bar t_2 .
```
第二式对每个 $s\equiv3\pmod6$ 成立，$c_v-c_u$ 和右端都与 $s$ 无关。取 $s=3$ 与 $s=9$ 相减，$(c_v-c_u)v^2(1-v^6)=0$。$v$ 是奇根且 $v\notin\mu_3$，故 $v^6\ne1$，$c_v=c_u$，$t_1+t_2=3o$。

各情形都有 $c_u=c_v=-S/(a\nu^s)$，而 $\nu^s=\pm\mathrm i$，所以 $c_u$ 是纯虚数。于是 $\tau:=g_5^{-1}g_3=g_6^{-1}g_4$ 是 $x\mapsto\bar x+c_u$，它是关于直线 $\operatorname{Im}x=\operatorname{Im}c_u/2$ 的反射。

(1) 由 (2)，$c_v=c_u$ 且 $c_u+\bar c_u=0$。于是对 $s\equiv1\pmod6$ 有 $C_s=\gamma_0+\bar c_uE_{s+1}$，
```math
   C_sE_{s+1}^*+C_s^*E_{s+1}=\gamma_0E_{s+1}^*+\bar\gamma_0E_{s+1}+(c_u+\bar c_u)E_{s+1}E_{s+1}^*=\gamma_0E_{s+1}^*+\bar\gamma_0E_{s+1} .
```
引理 7.3(2) 成为
```math
   \gamma_0\bar u^{s+1}Z^{-p}+\gamma_0\bar v^{s+1}Z^{-q}+\bar\gamma_0u^{s+1}Z^{p}+\bar\gamma_0v^{s+1}Z^{q}=0 .
```
$p,q$ 不全为零，这个等式在交换 $u,v$ 下不变，不妨设 $p\ne0$。指数 $-p$ 不等于 $-q$ 和 $p$。若 $q\ne-p$，它也不等于 $q$，$Z^{-p}$ 的系数 $\gamma_0\bar u^{s+1}$ 为零，$\gamma_0=0$。若 $q=-p$，$Z^{-p}$ 的系数是 $\gamma_0\bar u^{s+1}+\bar\gamma_0v^{s+1}$，所以 $\gamma_0=-\bar\gamma_0(uv)^{s+1}$。取 $s=1$ 与 $s=7$，若 $\gamma_0\ne0$ 则 $(uv)^6=1$，与 $uv\notin\mu_3$ 矛盾。故 $\gamma_0=0$。连同 $t_1+t_2=3o$ 即得 (1)。

(3) 由 (1)，$U=P\cup rP\cup r^2P$ 在 $r$ 下不变，所以 $W=\overline{T\setminus U}=D_1\cup D_2$ 也在 $r$ 下不变，这里 $D_2=g_4D$。令 $\Sigma_D$ 为 $D$ 各边外法向的类的集合。$\tau D=D$，故 $\Sigma_D=-\Sigma_D$。$p\ne q$，可取加性映射 $\lambda$，在所涉及的类上取值互异，且 $\lambda(p)>\lambda(q)$。设 $e_1$ 是 $\Sigma_D$ 中 $\lambda$ 的最大点，则 $-e_1$ 是最小点。$D_1$ 的边的类取自 $p+\Sigma_D$，$D_2$ 的取自 $q+\Sigma_D$。类 $p+e_1$ 高于 $D_2$ 的所有类，所以 $D_1$ 的这一类的边不被 $D_2$ 盖住，全在 $\partial W$ 上。反过来 $\partial W$ 上这一类的边只能来自 $D_1$。即 $g_3(\partial_{e_1}D)$ 恰是 $\partial W$ 中类 $p+e_1$ 的部分。$r$ 保持类，故它在 $r$ 下不变。同理 $g_4(\partial_{-e_1}D)$ 是 $\partial W$ 中最低的类 $q-e_1$ 的部分，也在 $r$ 下不变。

于是 $\partial_{e_1}D$ 在绕 $o_3=g_3^{-1}o$ 转 $120^\circ$ 下不变，$\partial_{-e_1}D$ 在绕 $o_4=g_4^{-1}o$ 转 $120^\circ$ 下不变。又 $\partial_{-e_1}D=\tau(\partial_{e_1}D)$ 在绕 $\tau o_3$ 转 $-120^\circ$ 下不变。若 $o_4\ne\tau o_3$，这两个旋转的复合是非零平移，而它保持非空有界集 $\partial_{-e_1}D$，不可能。故 $o_4=\tau o_3$。令 $\Theta=g_4\tau g_3^{-1}$，则 $\Theta o=g_4\tau o_3=g_4o_4=o$。有不动点的反向等距是关于过该点的一条直线的反射。它的线性部分是 $v\sigma\bar u=uv\sigma$。最后 $\Theta g_3P=g_4\tau P=g_6P$，$\Theta g_5P=\Theta g_3\tau P=g_4P$。$\square$

定理 4 与六阶群的位置结论平行，并多出 (2)。在它的条件下还有以下事实。

* $W=D_1\cup\Theta D_1$ 在 $r$ 和 $\Theta$ 生成的六阶二面体群下不变。$\Theta$ 的线性部分是 $uv\sigma$。它的轴平行于 $T$ 的边当且仅当 $uv\in\mu_3$，是 $T$ 的中线当且仅当 $uv\in-\mu_3$。前者被条件排除，后者与 $-1\notin H$ 矛盾。所以 $\Theta$ 的轴既不平行于边也不是中线，$\Theta T\ne\pm T$，这里 $-T$ 指 $T$ 关于 $o$ 的中心对称像。其中 $\Theta T\ne T$ 只用到 $-1\notin H$。$uv$ 不是单位根时，$\Theta$ 的轴与中线的夹角不是 $\pi$ 的有理倍数。
* $W\subset T\cap\Theta T$。$T\setminus\Theta T$ 是 $T$ 的三个角上的小三角形，它们含于 $P\cup rP\cup r^2P$。
* 由引理 7.1(2)，$D$ 的有向边长处处为零。
* 对 $\Sigma$ 的凸包的每个顶点类 $e$，有 $\partial_eP=\tau(\partial_{-e}P)$，$P$ 与 $\tau P$ 在这些边的两侧。所以这些边都落在 $P$ 与 $\tau P$ 的公共边界上，不出现在 $\partial D$ 上。这由引理 7.2 和 (2) 得到：取一般位置的 $\lambda$，使它在 $\Sigma$ 上的最大点为 $e$。$\max(\lambda(p),\lambda(q))>0$ 时，用引理 7.2(2) 或交换 $u,v$ 后的同一结论。否则 $\max(-\lambda(p),-\lambda(q))>0$，由引理 7.2(1)，$-e$ 是 $-\lambda$ 的最大点，对 $-\lambda$ 和 $-e$ 用同一结论。
* $\tau$ 的轴不过 $o$。否则把原点取在 $o$，则 $t_1=t_2=0$，$c_u=c_v=0$，$N_1$ 的方程中平移项全部消失，与引理 7.3(1) 的证明同样矛盾。
* 记 $\ell$ 为 $\tau$ 的轴。若 $o$ 在 $D_1$ 的对称轴 $g_3(\ell)$ 上，则 $D_1$ 和 $D_2$ 各自在 $r$ 下不变，于是 $D_1$ 有以 $o$ 为心的六阶二面体对称。事实上这时 $o_3\in\ell$，$o_4=\tau o_3=o_3$，$\rho=g_4g_3^{-1}$ 保持 $o$，它是绕 $o$ 的旋转，转角为 $\arg(v/u)$，且 $D_2=\rho D_1$。对 $t>0$，记 $A_t$ 为以 $o$ 为心、半径 $t$ 的圆周上 $D_1$ 所占的角度集。$W$ 在该圆周上所占的是 $A_t$ 与 $A_t+\arg(v/u)$ 的并，两者只有有限个公共点，因为 $D_1\cap D_2$ 含于有限条线段的并。$W$ 在 $r$ 下不变，所以 $\mathbf 1_{A_t}$ 的第 $k$ 个 Fourier 系数乘以 $1+(u/v)^k$ 后在 $3\nmid k$ 时为零。$u/v$ 不是单位根，这个因子不为零，故 $A_t$ 除有限个点外在转 $120^\circ$ 下不变。于是 $D_1$ 与 $rD_1$ 只差一个零测集，两者都是有限个闭多边形的并，所以相等。$o$ 不在 $g_3(\ell)$ 上的情形没有类似的结论，但有下一条和第 7.6 小节的限制。
* 设 $o$ 不在 $g_3(\ell)$ 上。由可加性，$N_s(D)=N_s(P)+N_s(\tau P)=N_s(P)+N_s(P)^*+c_uL_s(P)$，内部分界线上的贡献相消，所以它的指数都在 $\Sigma_D$ 中。又 $L_s(D)=0$，所以 $N_s(D)$ 与原点的取法无关。则对每个 $s\equiv1\pmod6$，
```math
      E_{s-3}\,E_{s-2}\,E_s\ \text{整除}\ N_s(D).
```
  $N_1(D)$ 在 $Z=1$ 处的值是 $\oint_{\partial D}\bar x\,n\,ds=2|D|$，故 $N_1(D)\ne0$。$E_{-2}E_{-1}E_1$ 的指数是 $3p,2p+q,p+2q,3q$，模 $\mathbb Z(p-q)$ 同余，所以把 $N_1(D)$ 按指数模 $\mathbb Z(p-q)$ 的陪集分开，每一部分都被它整除。非零的一部分是单项式乘以 $Z^{p-q}$ 的 Laurent 多项式，被三个一次因子整除，最高项与最低项的指数至少相差 $3(p-q)$。所以 $\Sigma_D$ 中有两个类相差 $m(p-q)$，$m\ge3$。即 $D$ 的边的类沿 $p-q$ 方向至少跨三步。第 7.6 小节用边界的几何，对 $D_1$ 的每一条边得到同类的结论：那里外法向的轨道分得更细，每一段至少相连三项，即至少跨两步。

  证明用边上的二次矩和三次矩。把原点取在 $o$，这时 $r$ 是 $x\mapsto\omega x$，$t_i$ 和 $c_u$ 按新原点计算，即 $t_3,t_4$ 换成 $t_3+(u-1)o$、$t_4+(v-1)o$，$c_u$ 换成 $c_u-2\mathrm i\operatorname{Im}o$，仍是纯虚数。对多边形并 $X$ 和奇数 $s$ 令
```math
     V_s(X)=\sum n^sZ^{[n]}\!\int\bar x^2\,ds,\qquad V'_s(X)=\sum n^sZ^{[n]}\!\int|x|^2\,ds,\qquad J_s(X)=\sum n^sZ^{[n]}\!\int\bar x^3\,ds .
```
  它们与 $N_s$ 一样，对内部不交的并可加。若 $L_s(X)=0$，则对保向运动 $g:x\mapsto wx+t$ 有
```math
     V_s(gX)=Z^{[w]}\bigl(w^{s-2}V_s(X)+2w^{s-1}\bar t\,N_s(X)\bigr),\qquad
     V'_s(gX)=Z^{[w]}\bigl(w^{s}V'_s(X)+w^{s+1}\bar t\,N'_s(X)+w^{s-1}t\,N_s(X)\bigr),
```
```math
     J_s(gX)=Z^{[w]}\bigl(w^{s-3}J_s(X)+3w^{s-2}\bar t\,V_s(X)+3w^{s-1}\bar t^{\,2}N_s(X)\bigr).
```
  设 $s\equiv1\pmod6$。$W=g_3D\cup g_4D$ 在 $r$ 下不变，而 $r$ 把 $V_s,V'_s,N'_s,J_s$ 分别乘以 $\omega^{s-2},\omega^{s},\omega^{s+1},\omega^{s-3}$，都不等于 1，所以 $V_s(W)=V'_s(W)=N'_s(W)=J_s(W)=0$。$L_s(D)=0$，故 $N'_s(W)=E_{s+1}N'_s(D)$，而 $p\ne q$ 时 $E_{s+1}\ne0$，从而 $N'_s(D)=0$。于是
```math
     0=E_{s-2}V_s(D)+2\bigl(Z^pu^{s-1}\bar t_3+Z^qv^{s-1}\bar t_4\bigr)N_s(D),\qquad
     0=E_{s}V'_s(D)+\bigl(Z^pu^{s-1}t_3+Z^qv^{s-1}t_4\bigr)N_s(D).
```
  原点在 $o$ 时 $\Theta$ 是 $y\mapsto uv\bar y$，由 $g_4=\Theta g_3\tau$ 得 $t_4=uv\bar t_3-vc_u$。记 $o_3=g_3^{-1}o=-\bar ut_3$，
```math
     \delta=\tau o_3-o_3=c_u-2\mathrm i\operatorname{Im}(u\bar t_3),
```
  则 $v\bar t_4=u\bar t_3+\delta$，$t_4=(v/u)t_3-v\delta$。$\delta=0$ 当且仅当 $o_3$ 在 $\tau$ 的轴 $\ell$ 上，即 $o\in g_3(\ell)$。代入上面两式，
```math
     E_{s-2}\bigl(V_s(D)+2u\bar t_3N_s(D)\bigr)=-2\delta\,Z^qv^{s-2}N_s(D),\qquad
     E_{s}\bigl(V'_s(D)+\bar ut_3N_s(D)\bigr)=\delta\,Z^qv^{s}N_s(D).
```
  现在 $\delta\ne0$，而 $Z^qv^{s-2}$ 与 $Z^qv^s$ 是单位，故 $E_{s-2}$ 和 $E_s$ 都整除 $N_s(D)$。

  再用三次矩。记 $a=u\bar t_3$，$N_s(D)=E_{s-2}F$。上面第一式约去 $E_{s-2}$ 是 $V_s(D)+2aN_s(D)=-2\delta Z^qv^{s-2}F$，所以
```math
     V_s(D)+(2a+\delta)N_s(D)=\delta F\bigl(E_{s-2}-2Z^qv^{s-2}\bigr)=\delta F\bigl(u^{s-2}Z^p-v^{s-2}Z^q\bigr).
```
  把 $J_s(W)=0$ 展开，用 $\bar t_3=\bar ua$，$\bar t_4=\bar v(a+\delta)$，得
```math
     0=E_{s-3}\bigl(J_s(D)+3aV_s(D)+3a^2N_s(D)\bigr)+3\delta\,Z^qv^{s-3}\bigl(V_s(D)+(2a+\delta)N_s(D)\bigr).
```
  于是 $E_{s-3}$ 整除 $F\,(u^{s-2}Z^p-v^{s-2}Z^q)$。而 $(u^{s-2}Z^p-v^{s-2}Z^q)-uE_{s-3}=-v^{s-3}(u+v)Z^q$ 是单位，所以 $E_{s-3}$ 整除 $F$。最后
```math
     E_s-v^2E_{s-2}=u^{s-2}(u^2-v^2)Z^p,\qquad E_s-v^3E_{s-3}=u^{s-3}(u^3-v^3)Z^p,\qquad E_{s-2}-vE_{s-3}=u^{s-3}(u-v)Z^p
```
  都是单位，因为 $u/v$ 不是单位根。三个因子两两生成单位理想，所以它们的乘积整除 $N_s(D)$。

所以定理 2 的情形除第 7.7 小节列出的四种特殊转角外，都归结为 (7.3) 的几何排除。

### 7.6 $W$ 的边界与三个中心

本小节在定理 4 的条件下进一步限制 (7.3)，只用边界的几何，在定理 4 之外不再用矩。记
```math
   R=g_4g_3^{-1},\qquad \varepsilon=v/u .
```
$R$ 是保向运动，线性部分 $\varepsilon$ 不是单位根，所以它是绕某一点 $z$ 的无限阶旋转，并且 $D_2=g_4D=RD_1$，
```math
   W=D_1\cup RD_1 .   \tag{7.4}
```
由 $g_4=\Theta g_3\tau$，$R$ 是关于直线 $g_3(\ell)$ 的反射与 $\Theta$ 的复合，所以 $z$ 是 $D_1$ 的对称轴 $g_3(\ell)$ 与 $\Theta$ 的轴的交点。$z=o$ 当且仅当 $o\in g_3(\ell)$，这时 $R$ 就是第 7.5 小节的 $\rho$。

**带号边测度。** 对多边形并 $X$ 和单位向量 $n$，令 $\beta_X(n)$ 为 $\partial X$ 上外法向等于 $n$ 的部分的弧长测度，
```math
   \partial X(n)=\beta_X(n)-\beta_X(-n).
```
它是平面上有紧支集的有限带号测度，全质量为 $d_X(n)$。$\beta_X(n)$ 与 $\beta_X(-n)$ 集中在不相交的集合上，所以 $\partial X(n)=0$ 当且仅当 $X$ 没有外法向为 $\pm n$ 的边。若 $X_1,X_2$ 内部不交，则
```math
   \partial(X_1\cup X_2)(n)=\partial X_1(n)+\partial X_2(n),
```
因为公共边界上两者的外法向相反，贡献相消。线性部分为 $w$ 的保向运动 $g$ 满足 $\partial(gX)(wn)=g_*\,\partial X(n)$，$g_*$ 表示测度的前推。

**引理 7.4（三个中心）。** 设 $o_1,o_2,o_3$ 是平面上互异的三点，$m_1,m_2,m_3$ 是有紧支集的有限带号测度，$m_k$ 在绕 $o_k$ 转 $120^\circ$ 下不变。若 $m_1+m_2+m_3=0$，则 $m_1=m_2=m_3=0$。

**证明。** 把平面等同于 $\mathbb C$，$\langle\xi,x\rangle=\operatorname{Re}(\bar\xi x)$。令
```math
   f_k(\xi)=\int e^{-\mathrm i\langle\xi,\,x-o_k\rangle}\,dm_k(x).
```
它是 $\xi$ 的连续函数。由 $m_k$ 的不变性，$f_k(\omega\xi)=f_k(\xi)$。假设即 $\sum_ke^{-\mathrm i\langle\xi,o_k\rangle}f_k(\xi)=0$。把 $\xi$ 换成 $\omega^j\xi$，并用 $\langle\omega^j\xi,x\rangle=\langle\xi,\bar\omega^jx\rangle$，得
```math
   \sum_{k=1}^{3}e^{-\mathrm i\langle\xi,\,\bar\omega^jo_k\rangle}f_k(\xi)=0,\qquad j=0,1,2 .
```
系数行列式按排列展开，偶排列给出 $A,\omega A,\omega^2A$，奇排列给出 $B,\omega B,\omega^2B$：
```math
   \Delta(\xi)=\sum_{j=0}^{2}e^{-\mathrm i\langle\xi,\,\omega^jA\rangle}-\sum_{j=0}^{2}e^{-\mathrm i\langle\xi,\,\omega^jB\rangle},\qquad
   A=o_1+\bar\omega o_2+\bar\omega^2o_3,\quad B=o_1+\bar\omega o_3+\bar\omega^2o_2 .
```
直接计算，
```math
   A-B=(\bar\omega-\bar\omega^2)(o_2-o_3),\qquad A-\omega B=(1-\omega)(o_1-o_3),\qquad A-\omega^2B=(1-\bar\omega)(o_1-o_2),
```
三个中心互异，这三个差都不为零。频率互异的指数函数 $\xi\mapsto e^{-\mathrm i\langle\xi,y\rangle}$ 线性无关。若 $A\ne0$，则 $A,\omega A,\omega^2A$ 互异，且 $A$ 不等于任何 $\omega^jB$，频率 $A$ 在 $\Delta$ 中的系数是 1。若 $A=0$，则 $B\ne0$，频率 0 的系数是 3。所以 $\Delta$ 不恒为零。它是 $\xi$ 的实解析函数，零点集没有内点。在 $\Delta(\xi)\ne0$ 处三个 $f_k(\xi)$ 都为零，由连续性 $f_k$ 恒为零。于是 $m_k$ 的 Fourier 变换恒为零，$m_k=0$。$\square$

四个互异的中心可以有非平凡的关系：把上面 $j=0$ 的一行重复一次，得到的四阶行列式为零，按这一行展开，就是四个各自有三次对称的点测度的带号和为零。所以引理中的“三”不能改成“四”。定理 4(3) 的证明用到的是两个中心的情形。测度的有限性也不能去掉：平面上有三类三次旋转中心的周期点集，其计数测度关于三类中心都有三次对称。

**命题 7.5。** 在定理 4 的条件下，对单位向量 $n$，令 $I(n)$ 为使 $W$ 有外法向属于 $\varepsilon^k\mu_6n$ 的边的整数 $k$ 的集合，$I_1(n)$ 为对 $D_1$ 同样定义的集合。$\varepsilon$ 不是单位根，各轨道 $\varepsilon^k\mu_6n$（$k\in\mathbb Z$）两两不交，所以 $I(n)$ 与 $I_1(n)$ 都是有限集。

1. 以 $z$ 为心的任何圆周都不含于 $W$。特别地，$z$ 不是 $W$ 的内点。
2. $I(n)\subset I_1(n)\cup(I_1(n)+1)$。设 $a\in I_1(n)$ 而 $a-1\notin I_1(n)$。则 $D_1$ 的外法向属于 $\varepsilon^a\mu_6n$ 的边全在 $\partial W$ 上，$\partial W$ 上外法向属于这一轨道的边全是 $D_1$ 的边，这些边的并在 $r$ 下不变。设 $b\in I_1(n)$ 而 $b+1\notin I_1(n)$。则对 $D_2$ 和轨道 $\varepsilon^{b+1}\mu_6n$ 有同样的结论。特别地，$I_1(n)$ 非空时 $\min I(n)=\min I_1(n)$，$\max I(n)=\max I_1(n)+1$。
3. 设 $o\notin g_3(\ell)$，$[a,b]$ 是 $I_1(n)$ 中极大的一段连续整数。则 $b-a\ge2$，且 $I(n)\cap[a,b+1]$ 至少有四个元素。特别地，$I(n)$ 是空集，或至少有四个元素。

**证明。** (1) 设 $t>0$，$S_t$ 是以 $z$ 为心、半径 $t$ 的圆周，$A_t\subset\mathbb R/2\pi\mathbb Z$ 是 $D_1$ 在 $S_t$ 上所占的角度集。$D_2=RD_1$ 所占的是 $A_t+c$，$c=\arg\varepsilon$。$D_1\cap D_2$ 含于有限条线段的并，圆周与一条线段至多交于两点，所以 $A_t$ 与 $A_t+c$ 只有有限个公共点。若 $S_t\subset W$，则 $\mathbf 1_{A_t}(\theta)+\mathbf 1_{A_t}(\theta-c)=1$ 几乎处处成立。比较第 $k$ 个 Fourier 系数，$k\ne0$ 时 $\mathbf 1_{A_t}$ 的系数乘以 $1+\varepsilon^{-k}$ 等于零。$\varepsilon$ 不是单位根，这个因子不为零，所以 $\mathbf 1_{A_t}$ 几乎处处等于常数 0 或 1，上式左端几乎处处等于 0 或 2，矛盾。

(2) $D_1$ 与 $D_2$ 内部不交。除有限个点外，$\partial W$ 的点恰属于 $D_1$、$D_2$ 之一，$W$ 在该点附近与它重合：例外的只有两者的顶点和不平行的边的交点，而两条边重合的地方两者分居两侧，不在 $\partial W$ 上。所以 $W$ 的边的外法向是 $D_1$ 或 $D_2$ 的外法向。$D_2=RD_1$ 的外法向是 $D_1$ 的外法向乘以 $\varepsilon$，于是 $I(n)\subset I_1(n)\cup(I_1(n)+1)$。

设 $a\in I_1(n)$，$a-1\notin I_1(n)$。$D_2$ 没有外法向属于 $\varepsilon^a\mu_6n$ 的边，而 $-1\in\mu_6$，所以 $D_2$ 的边都不与 $D_1$ 的这类边平行。取 $D_1$ 的一条这类的边，它上面除有限个点外的点 $x$ 都不在 $\partial D_2$ 上。$x$ 也不是 $D_2$ 的内点，否则 $x$ 附近 $D_1$ 的内点落在 $D_2$ 的内部。所以 $x\notin D_2$，$W$ 在 $x$ 附近与 $D_1$ 重合，$x\in\partial W$。$\partial W$ 是闭集，故整条边在 $\partial W$ 上，特别地 $a\in I(n)$。$\partial W$ 上的这类边不来自 $D_2$，只能来自 $D_1$。所以 $D_1$ 的这类边的并，就是 $\partial W$ 上外法向属于 $\varepsilon^a\mu_6n$ 的边的并。$r$ 保持 $W$，把外法向乘以 $\omega$，保持这个轨道，故这个并在 $r$ 下不变。对 $D_2$ 和 $\varepsilon^{b+1}\mu_6n$ 的论证相同，这时用的是 $D_1$ 没有这类边。取 $a=\min I_1(n)$，$b=\max I_1(n)$，连同第一句的包含关系即得最后一句。

(3) 对多边形并 $X$ 和整数 $k$ 记
```math
   \Pi_k(X)=\sum_{j=0}^{2}\partial X(\omega^j\varepsilon^kn).
```
三项分别集中在三个互不平行方向的线段上，关于弧长绝对连续，而不平行的线段至多交于一点，所以 $\Pi_k(X)=0$ 当且仅当三项都为零，即 $X$ 没有外法向属于 $\varepsilon^k\mu_6n$ 的边。于是 $I(n)=\{k:\Pi_k(W)\ne0\}$，$I_1(n)=\{k:\Pi_k(D_1)\ne0\}$。由 (7.4)、可加性和 $\partial(RD_1)(n')=R_*\,\partial D_1(\bar\varepsilon n')$，
```math
   \Pi_k(W)=\Pi_k(D_1)+R_*\,\Pi_{k-1}(D_1).
```
记 $x_k=R^{-k}_*\Pi_k(D_1)$，上式即 $R^{-k}_*\Pi_k(W)=x_k+x_{k-1}$。$[a,b]$ 是极大的一段，所以 $x_{a-1}=x_{b+1}=0$，交错求和时相邻两项相消：
```math
   \sum_{k=a}^{b+1}(-1)^kR^{-k}_*\,\Pi_k(W)=0 .   \tag{7.5}
```
换一种说法，$R^{-k}W=R^{-k}D_1\cup R^{1-k}D_1$，各个 $R^{-k}W$ 在方向 $\pm\mu_3n$ 上的边测度交错相加为零。

$rW=W$，$r$ 的线性部分是 $\omega$，故 $r_*\,\partial W(n')=\partial W(\omega n')$，$\Pi_k(W)$ 在 $r$ 下不变，$R^{-k}_*\Pi_k(W)$ 在 $R^{-k}rR^{k}$ 下不变。后者是绕 $R^{-k}(o)$ 转 $120^\circ$ 的旋转。$z\ne o$，而 $R$ 是绕 $z$ 的无限阶旋转，所以各点 $R^{-k}(o)$ 互异。(7.5) 的两个端项是 $R^{-a}_*\Pi_a(D_1)$ 和 $R^{-b}_*\Pi_b(D_1)$ 的 $\pm1$ 倍，都不为零。若 (7.5) 中非零的项不超过三个，它就是至多三个非零测度之间的关系，它们关于互异的中心各有三次对称，不足三个时补上零测度，与引理 7.4 矛盾。所以非零的项至少四个，即 $I(n)\cap[a,b+1]$ 至少有四个元素，$b+1-a\ge3$。若 $I(n)$ 非空，由 (2) $I_1(n)$ 也非空，取它的任意一段即得最后一句。$\square$

证明中 (1) 只用到 (7.4)、$D_1$ 与 $RD_1$ 内部不交，以及 $R$ 是无限阶旋转。(2) 除 $r$ 不变性一句外只用到 $D_2=RD_1$，以及 $D_1$ 与 $D_2$ 内部不交。(3) 另外用到 $rW=W$ 和 $z\ne o$。$D$ 关于 $\ell$ 的对称性和 $W$ 在 $\Theta$ 下的不变性只用来确定 $z$ 的位置。

命题 7.5(2) 把定理 4(3) 证明中对最高、最低的类所作的观察推广到每一段。设 $[a,b]$ 是 $I_1(n)$ 中极大的一段连续整数。$D_1$ 的外法向属于 $\varepsilon^a\mu_6n$ 的边的并在 $r$ 下不变。$D_2=RD_1$ 的外法向属于 $\varepsilon^{b+1}\mu_6n$ 的边的并也在 $r$ 下不变，所以 $D_1$ 的外法向属于 $\varepsilon^b\mu_6n$ 的边的并在 $R^{-1}rR$ 下不变。后者是绕 $R^{-1}(o)$ 转 $120^\circ$ 的旋转，而 $R^{-1}(o)$ 是 $o$ 关于 $g_3(\ell)$ 的镜像。即每一段两端的边各有三次对称，中心分别是 $o$ 和它的镜像。

于是 (7.3) 分成两种情形。

* **$o\in g_3(\ell)$。** 这时 $z=o$，$D_1$ 与 $D_2$ 各自在 $r$ 下不变（第 7.5 小节）。由命题 7.5(1)，$o$ 不是 $W$ 的内点，所以 $o\in U$，再由 $r$ 不变性，$o\in P\cap rP\cap r^2P$。进一步，设 $t$ 不超过 $T$ 的内切圆半径，则以 $o$ 为心、半径 $t$ 的圆周 $S_t$ 含于 $T$，$S_t\setminus W$ 是 $S_t$ 的非空开子集且含于 $U$，所以 $P$ 在 $S_t$ 上占有正的弧长。这时各中心 $R^{-k}(o)$ 重合，引理 7.4 不给出限制。
* **$o\notin g_3(\ell)$。** 由命题 7.5(3)，对每个 $n$，$I_1(n)$ 是若干段长度至少为 3 的连续整数之并。所以 $D_1$ 的每一条边都在这样的三条边之中：它们的外法向依次属于 $\varepsilon^k\mu_6n'$（$k=0,1,2$），$n'$ 是某个单位向量。回到 $D=g_3^{-1}D_1$，$\Sigma_D$ 的每个类都属于 $\Sigma_D$ 中某个公差为 $q-p$ 的三项等差数列。第 7.5 小节最后一条用矩得到的是：$\Sigma_D$ 中有两个类相差 $m(p-q)$，$m\ge3$。两个结论互不包含。这里的结论对 $D_1$ 的每一条边成立，三项是相连的，在定理 4 之外不再用矩，所用的轨道 $\varepsilon^k\mu_6n$ 也比 $\Lambda$ 中的类分得细；那里的 $m\ge3$ 只对 $N_1(D)$ 不为零的陪集成立。又 $D$ 的有向边长为零，所以 $d_W=0$，$W$ 的外法向成对出现，连同 $r$ 不变性，$I(n)$ 中每个 $k$ 对应的轨道 $\varepsilon^k\mu_6n$ 中六个向量都是 $W$ 的外法向。取 $W$ 的一条边的外法向 $n$，$I(n)$ 至少有四个元素，于是 $\partial W$ 至少有 24 个互异的外法向。

第二种情形还有如下结构。这时 $D_1$ 不在 $r$ 下不变：否则它在 $r$ 和关于 $g_3(\ell)$ 的反射下都不变，后者的轴不过 $o$，两者生成的群含非零平移，与 $D_1$ 有界矛盾。$D_1$ 也不等于任何 $r^jD_2$：否则它在 $r^jR$ 下不变，而 $r^jR$ 的线性部分 $\omega^j\varepsilon$ 不是单位根，$D_1$ 的外法向却只有有限个。于是 $W=r^jD_1\cup r^jD_2$（$j=0,1,2$）是三种互异的分解。对 $i,j,k\in\{1,2\}$ 令 $C_{ijk}$ 为 $D_i\cap rD_j\cap r^2D_k$ 的内部的闭包。这八块内部两两不交，并集是 $W$。$r$ 把 $C_{ijk}$ 映成 $C_{kij}$，$\Theta$ 把它映成 $C_{i'k'j'}$，撇号表示 1 与 2 互换。所以 $K_1=C_{111}$ 与 $K_2=C_{222}=\Theta K_1$ 各自在 $r$ 下不变，其余六块在 $r$ 和 $\Theta$ 生成的群下构成一个轨道，面积相等，$D_1$ 是 $K_1$ 与其中三块之并。$D_1\ne rD_1$ 而两者面积相等，所以 $D_1$ 不含于 $rD_1$，$D_1\cap rD_2$ 有内点。它的内部的闭包是 $C_{121}\cup C_{122}$，所以这六块都有内点。由命题 7.5(2) 的证明，$D_1$ 每一段最低轨道上的边，除有限个点外，附近 $W$ 与 $D_1$、$rD_1$、$r^2D_1$ 都重合，所以这些边在 $K_1$ 的边界上，$K_1$ 也有内点。

这六块的边，外法向都属于 $D_1$ 与 $D_2$ 公有的轨道，即满足 $k\in I_1(n)\cap(I_1(n)+1)$ 的轨道 $\varepsilon^k\mu_6n$。事实上，设 $C$ 是其中一块，$x$ 是它的一条边上的点，不是 $C$ 的顶点，也不是六个集合 $r^mD_l$ 中任何一个的顶点。定义 $C$ 的三个集合都含 $x$，所以每一个在 $x$ 附近或者是整个圆盘，或者是以过 $x$ 的一条直线为界的半圆盘。$C$ 在 $x$ 附近是以该边为界的半圆盘，又是这三者之交的内部的闭包。所以三者不全是整个圆盘，其中的半圆盘都与 $C$ 的这一个重合，否则交集在 $x$ 附近是小于平角的角域，或者没有内点。设其中的 $r^mD_l$ 是半圆盘。若 $x$ 是 $W$ 的内点，则另一侧属于 $r^mD_{l'}$，$r^mD_1$ 与 $r^mD_2$ 在 $x$ 处都有沿这条边的边。若 $x\in\partial W$，则三个集合在 $x$ 附近都不是整个圆盘，都有沿这条边的边，而其中既有 $D_1$ 的像也有 $D_2$ 的像。$r$ 保持各轨道，$-1\in\mu_6$，所以两种情形下该边的外法向所在的轨道上 $D_1$ 和 $D_2$ 都有边。

两种情形都没有排除。

在带号边测度的层面，$o\notin g_3(\ell)$ 时用到的关系可以同时成立，并且链长恰为四。取四个中心 $R^k(o)$（$0\le k\le3$）的余子式关系 $\sum_k(-1)^k\mu_k=0$，$\mu_k$ 由六个带号点组成，关于 $R^k(o)$ 有三次对称。再取一组以原点为心、有六阶二面体对称、每个方向上带号长度为零的线段 $E_0$，法向取自 $u\varepsilon^2\mu_3$。令 $C_k=R^{-k}_*(\mu_k*E_0)$，$*$ 是卷积，$C_k$ 充当 $\Pi_{-k}(W)$。再令
```math
   B=\bigl(C_1-R_*C_2+R^2_*C_3\bigr)+\bigl(C_2-R_*C_3\bigr)+C_3
```
充当 $\partial D_1$，三个括号依次是第 $-1,-2,-3$ 层。则 $B+R_*B=C_0+C_1+C_2+C_3$，它在 $r$ 和 $\Theta$ 下不变，法向恰好落在四个轨道中，而 $B$ 关于 $g_3(\ell)$ 对称，有向边长为零。法向 $u\varepsilon^2$ 的取法是 $\Theta$ 把第 $-k$ 层换成第 $k-3$ 层所要求的：$\Theta$ 的线性部分是 $uv\sigma$，它把 $\varepsilon^{-k}\mu_6n$ 换成 $\varepsilon^{k-3}\mu_6n$，当且仅当 $n^2\in\mu_6\,v^4/u^2$。[centres_check.py](centres_check.py) 的第 4 部分核对了这个例子。它不是某个区域的边界：对每个法向，它的一次矩都为零，从而 $N_s$ 全为零，而区域 $D$ 有 $N_1(D)\ne0$。这与第 7.5 小节最后一条一致：那里的整除性证明只用到这里列出的形式性质，而这个例子的 $N_s$ 只有相邻的三项，被 $E_{s-3}E_{s-2}E_s$ 整除时只能为零。所以命题 7.5(3) 中的“四”不能仅凭 (7.5) 和这些对称性改进。要排除这一情形，必须用到边测度来自一个区域这一点，或者 $U$ 一侧的条件。

### 7.7 其余未处理的情形

* **(7.3) 的几何排除。** 没有做。第 7.6 小节把它分成两种情形，各有部分限制。第二种情形蕴含下面只涉及 $W$ 的问题有解：是否存在内部非空的多边形并 $D_1$、绕一点 $z$ 的无限阶旋转 $R$ 和一点 $o\ne z$，使得 $D_1$ 与 $RD_1$ 内部不交，且 $D_1\cup RD_1$ 在绕 $o$ 转 $120^\circ$ 的旋转下不变。由命题 7.5 证明之后的说明，该命题的三条对这个问题的任何解都成立，其中条件 $o\notin g_3(\ell)$ 换成 $z\ne o$。在这个问题里 $D_1$ 由 $D_1\cup RD_1$ 和 $R$ 决定：若 $D_1'$ 是另一个解而两个并相同，则在以 $z$ 为心的每个圆周上，两者所占角度集的示性函数之差 $f$ 满足 $f(\theta)+f(\theta-c)=0$ 几乎处处成立，$c$ 是 $R$ 的转角，与命题 7.5(1) 的证明一样比较 Fourier 系数得 $f=0$，于是 $D_1$ 与 $D_1'$ 只差一个零测集，两者都是有限个闭多边形的并，所以相等。这个问题没有判定。若它无解，第二种情形就不出现。
* **定理 4 条件之外的无限情形。** 共四种。上面的证明只给出部分结论，完整的位置结论没有证明。
  * $u/v$ 是单位根，即 $p=q\ne0$：(1) 成立。这时 $\zeta=v/u$ 是奇根，$\bar u^2+\bar v^2\ne0$，引理 7.3(2) 在 $s=1$ 时的 $Z^{-p}$ 项给出 $\gamma_0=0$。(7.2) 中 $E_{s-1}=(u^{s-1}+v^{s-1})Z^p$ 是非零单项式，$E_{s-1}S$ 的指数含于 $\{0,p\}$，自伴的 $S$ 只能是实常数，于是 $Z^0$ 项给出 $t_1+t_2=3o$。

    若再有 $u\ne v$，则 $c_v=-\bar c_u$。直接计算，这等价于 $g_6g_3^{-1}=g_4g_5^{-1}$，即有一个线性部分为 $uv\sigma$ 的反向等距，把 $g_3P$ 映成 $g_6P$，把 $g_5P$ 映成 $g_4P$。证明如下。记 $w=\bar c_u+c_v$。(7.2) 在 $s=3$ 时的 $Z^p$ 项说明 $(c_u+c_v\zeta^2)/(1+\zeta^2)$ 是纯虚数，乘以 $|1+\zeta^2|^2$ 后取实部，得 $\operatorname{Re}w+\operatorname{Re}(w\zeta^2)=0$。引理 7.3(2) 在 $s=1$ 时是 $\operatorname{Re}\bigl[(u^2\bar c_u+v^2\bar c_v)(\bar u^2+\bar v^2)\bigr]=0$，展开即 $\operatorname{Re}w+\operatorname{Re}(\bar w\zeta^2)=0$。两式相减得 $\operatorname{Im}w\cdot\operatorname{Im}\zeta^2=0$，相加得 $\operatorname{Re}w\cdot(1+\operatorname{Re}\zeta^2)=0$。$\zeta\ne1$ 是奇根，$\zeta^2\ne\pm1$，所以 $w=0$。这时 $c_u$ 是否为纯虚数没有结论。$u=v$ 时两式都只给出 $\operatorname{Re}(c_u+c_v)=0$。
  * $v\in\mu_3$，这时 $q=0\ne p$：定理 4 的证明仍给出 $c_u$ 是纯虚数，即 $g_5^{-1}g_3$ 是反射，以及 $(c_v-c_u)v^2=3\bar o-\bar t_1-\bar t_2$。引理 7.3(2) 的 $Z^{-p}$ 项给出 $\gamma_0=-v^2(\bar c_v+c_u)=-v^2\,\overline{(c_v-c_u)}$。两式合起来是
```math
        \omega t_1+\omega^2t_2=v\,(t_1+t_2-3o).
```
    所以这时定理 4 的三条结论成立，当且仅当 $c_u=c_v$，当且仅当 $t_1+t_2=3o$。这时 $g_4P$ 与前三份中线性部分同为 $v$ 的那一份地位相同，两者互换后仍是 (3.4) 的形式，上面的等式不能区分它们。$u\in\mu_3$ 时对称。
  * $uv\in\mu_3$，这时 $q=-p\ne0$：(2) 成立，$t_1+t_2=3o$，且 $\gamma_0=-\bar\gamma_0(uv)^2$。
* **零星类。** 第 6 节列出的奇数阶零星类，都通过 N1 至 N4，没有进一步检验。
* **有限奇数阶的主族。** $m\ge9$ 时位置与几何两步均未做。
* **含半转。** 偶数阶有限群和含半转的无限群。一阶条件在偶数频率上没有信息，幸存类很多。偏轴的十二阶群就有 53 类未处理。无限群含半转时，一般偏转下还有满足定理 1 的朝向。例如保向五份为 $1,\omega,\omega^2,\rho,-\bar\rho$，反向两份为 $x\mapsto\bar\rho\bar x$ 与 $x\mapsto-\rho\bar x$，$\rho$ 的阶无限。这时 $\Delta_s=9$（$s\equiv3\bmod 6$），$\Delta_1=0$。
* **不含三阶旋转。** 仍是[偶数阶篇](../../triangle_more/result/reflect/even.md)和[奇异频率篇](../../triangle_more/result/reflect/singular.md)留下的 $10\mid m$ 的情形，第 6 节给出了 $m\le50$ 的一阶幸存类数。

## 8. 复算

在本目录执行，需要支持 C++17 和 128 位整数的编译器，以及 Python 3.10 以上的标准库。

~~~sh
c++ -O3 -std=c++17 census.cpp -o /tmp/t7census
/tmp/t7census 15 tilt > /tmp/c15_tilt.txt
python3 -B census_post.py -q -o /tmp /tmp/c15_tilt.txt
python3 -B edge_search.py 4
python3 -B edge_search.py 2 9
python3 -B laurent_search.py 6 1
python3 -B moment_check.py
python3 -B graded_check.py
python3 -B expansion_check.py
python3 -B position_check.py
python3 -B quadratic_check.py
python3 -B centres_check.py
python3 -B edge_check.py
~~~

第二行的轴型取 `tilt`、`med`、`edge`，分别是偏轴、中线、沿边。标准错误输出给出枚举总数和各条件丢弃的个数。第三行打印非主族的类和一行汇总，`closed=True` 表示各类的轨道都在幸存集内，`exact failures=0` 表示各类代表的精确复核全部通过，并把类表写入 `-o` 指定的目录。大的 $m$ 用 [run_census.sh](run_census.sh) 并行，在放有可执行文件 `census` 的目录运行 `sh run_census.sh 45 tilt 8`。枚举量约为 $(2m)^6/720$。在一台 112 核的服务器上用 56 个进程，偏轴型 $m=63$ 约 50 秒，$m=81$ 约 3 分钟，$m=93$ 约 20 分钟，$m=99$ 约 13 分钟，$m=105$ 约 43 分钟，中线型和沿边型 $m=63$ 各约 100 秒。这些是实测的墙上时间，受同机其他任务影响。[census_post.py](census_post.py) 处理 $m=105$ 的一百二十七万个幸存重集约需半分钟。

## 9. 范围

* 定理 1 至 4，引理 3.1、7.1、7.2、7.3、7.4，命题 3.2、4.1、7.5，以及第 7.5 小节各条附注和第 7.6 小节命题 7.5 之后的各段说明是手工证明，未经正式审阅。命题 4.1 的论证取自所引旧稿，这里只核对了各轴型下的常数。定理 2 依赖[无限角群篇](../../triangle_more/result/reflect/infinity.md)第 1 节的引理、[对称伙伴定理](../../triangle_more/result/partners.md)、[反射篇](../../triangle_more/result/reflect/large.md)，以及权不超过 6 的极小消失和的分类。
* 第 6 节是计算机辅助结果，范围以表为准。它说明哪些朝向通过四个必要条件，不说明这些朝向可实现。
* 第 3.5 小节的两个搜索只是对证明的抽查。[moment_check.py](moment_check.py) 和 [graded_check.py](graded_check.py) 只用数值例子核对第 7.4 小节的变换公式、母图上的取值、可加性，以及引理 7.3 证明中七份求和的展开式。前者把各类合并，后者保留类的指数，但其中 $u,v$ 的类都不为零。[expansion_check.py](expansion_check.py) 对 17 组 $(u,v)$ 重做展开式的核对，其中包括 $u$ 或 $v$ 是单位根、$q=-p$、$q=\pm2p$ 和 $q=p$ 的情形。[position_check.py](position_check.py) 用线性代数核对定理 4 的代数部分和第 7.7 小节的部分结论。它对两千多组满足定理条件的 $(u,v)$（加参数 `full` 时是 28108 组，约需两分钟），包括 $p=0$、$q=0$、$q=-p$ 和 $p,q$ 共线的情形，求出 (7.2)（$s=3,9$）与引理 7.3(2)（$s=1,7$）在未知量 $(3\bar o-\bar t_1-\bar t_2,\,c_u,\,c_v,\,\gamma_0)$ 上的实解空间，结果都恰是 $\mathbb R\,(0,\mathrm i,\mathrm i,0)$。其中 $S$ 当作支在一个指数窗口内的未知自伴多项式，不预设它是常数。对四种例外情形，它核对第 7.7 小节所列的关系，并确认这些方程的解空间确实更大。[quadratic_check.py](quadratic_check.py) 用数值例子核对第 7.5 小节最后一条所用的二次矩和三次矩恒等式。[centres_check.py](centres_check.py) 核对引理 7.4 证明中的行列式展开和四个中心的余子式关系，在 Eisenstein 整数格点上用有理数的精确秩验证三个中心时无关系，并核对第 7.6 小节末尾的形式例子。[edge_check.py](edge_check.py) 用有理坐标的小例子精确核对带号边测度的可加性、变换公式、(7.5) 和命题 7.5(2)。其中 $\varepsilon=(3+4\mathrm i)/5$，转 $120^\circ$ 的旋转没有有理坐标，所以轨道按 $\pm1$ 而不是按 $\mu_6$ 合并，$\Pi_k$ 换成单独一个方向上的带号边测度。五个例子中有两个的 $I_1(n)$ 有间断，其中一个的 $D_1$ 与 $RD_1$ 有公共的边界线段。这些小例子没有三次对称，命题 7.5(3) 中用到引理 7.4 的一步没有数值例子可以核对，因为不知道 (7.3) 的任何实例。第 7.1 至 7.5 小节先后由两次独立的逐步复算核对过，第二次针对放宽条件后的引理 7.3 和定理 4。第 7.5 小节最后一条由第三次复算核对，其中三次矩的因子 $E_{s-3}$ 是这次复算提出的，写入前重新推导过，所用的恒等式由 quadratic_check.py 数值核对，写入后的证明没有再经独立复算。第 7.6 小节由第四、第五两次复算核对：第四次针对引理 7.4 和命题 7.5 的初稿，命题 7.5(3) 按连续段的表述是这次提出的；第五次针对改写后的命题 7.5 及其后的各段说明。各次复算都没有发现数学错误。第五次复算之后只按它的意见改了措辞，补了几句论证，给 edge_check.py 加了一个例子，并在第 7.7 小节第一条写入了只涉及 $W$ 的问题及其中的唯一性说明，这些改动没有再经独立复算。这不等于正式审阅。
* 主族的几何排除、定理 4 条件之外的位置结论、零星类、含半转的群都没有处理。正三角形能否七等分仍未解决。
