# 反射七等分必须含半转或三阶旋转

> 研究稿，未经同行评审 · [结果导读](../../../RESULTS.md) · [复核范围](../../../VERIFICATION.md) · [在先工作](../../../PRIOR-ART.md)

**定理。** 任取正三角形分成七个全等部分的一组等距放置，每份可以是有限个闭多边形的并，内部互不相交。从一份到各份的线性部分所生成的群，必含半转或 $120^\circ$ 旋转。

假设两者均不含。由[无三阶旋转篇](odd.md)，这组等距运动的旋转子群有限，阶为 $m=fd$，且
```math
             (m,6)=1,\qquad 5\mid f,\qquad
                    \varphi(m)\le4d,\qquad f\ge25.                \tag{1}
```
其中 $f=5$ 的排除使用了[一段标准库程序](quintet.py)作精确运算。以下 $f\ge25$ 不靠有限枚举。

由[同心投影](flat.md)、[位移秩定理](narrow.md)和[补回频率约束](lift.md)，可沿用下列记号。旋转群 $H=\mu_m$，七份为
```math
 Q-b,\quad\bar Q-\bar b,\qquad
                   c+\rho r_i Q+u_i\quad(0\le i<5).
```
其中 $c$ 为实数，$r_i$ 生成 $\mu_f$，$r_0=1$，$\rho$ 生成 $H/\mu_f$，
$u_i\in Ku$，$K=\mathbb Q(\mu_m)$，$u\ne0$ 为实数。平面指数按 $Ku$ 的陪集投影，记作 $\pi$。母图的两条边向量在 $K$ 上线性无关，因而至少有一条边 $v_0v_1$ 的向量在投影后非零。记
```math
                              v=\pi(v_1-v_0)\ne0 .
```

## 1. 一个大素数

先证
```math
                m>5^{2f},\qquad d-1>5^f,\qquad \varphi(m)>2f .
                                                                    \tag{2}
```
写 $m$ 的不同素因子为 $p_1<\cdots<p_s$。因 $p_i\ge5$ 且与 6 互素，有 $p_i\ge3i+1$。若 $m\le5^{2f}$，则 $s\le2f$，进而
```math
 \frac f4\le\frac m{\varphi(m)}
     \le\prod_{i=1}^s \left(1+\frac1{3i}\right)
     \le(e s)^{1/3}\le(2ef)^{1/3}<\frac f4 .
```
最后一步因 $f\ge25$。这证明第一式。余两式由 $d=m/f$ 及奇数 $m$ 满足 $\varphi(m)\ge\sqrt m$ 立即得到。

**引理。** 存在素数 $p>5^f$，使特征 $p$ 下的 $Z^2+5Z+1$ 有一个根的乘法阶为 $d$。

**证明。** 令 $\alpha,\alpha^{-1}$ 为该二次式的两个复根，其中 $|\alpha|<1/4,\ |\alpha^{-1}|>4$。考虑正整数
```math
                N=\big|\Phi_d(\alpha)\Phi_d(\alpha^{-1})\big|
                     >(9/4)^{\varphi(d)}>d^2.
```
第一个下界来自每个根到单位圆的距离，第二个用 $\varphi(d)\ge\sqrt d$ 及 (2)。

对于每个 $p\mid d$，有 $p\ge5$，且 $p$ 在 $N$ 中的次数至多为 2。事实上在二次域中取 $p$ 上方的任一赋值，按 $\nu(p)=1$ 归一。若 $\nu(\Phi_d(\alpha))>0$，则 $\alpha$ 约化后阶数整除 $d/p$，因特征 $p$ 中 $X^d-1=(X^{d/p}-1)^p$。记 $z=\alpha^{d/p}-1$，有 $\nu(z)\ge1/2$。由二项展开，
```math
 \nu\left(\frac{\alpha^d-1}{\alpha^{d/p}-1}\right)
        =\nu\left(\frac{(1+z)^p-1}{z}\right)=1 .
```
因为首项是 $p$，其余每项赋值都大于 1。该商有因子 $\Phi_d(\alpha)$，故后者赋值至多为 1。对 $\alpha^{-1}$ 同理。

于是 $N$ 有不整除 $d$ 的素因子 $p$。此时 $X^d-1$ 无重根，约化后的 $\alpha$ 或 $\alpha^{-1}$ 有阶 $d$。因 Frobenius 或者固定该根或者送它到逆元，故 $d\mid p-1$ 或 $d\mid p+1$。由 (2) 得 $p>5^f$，引理成立。


## 2. 加上约束的端点矩阵

固定这个 $p$。令 $\mathcal O$ 为 $K$ 的整数环在 $p$ 上方某个素理想处的局部化，剩余域记为 $\kappa$。因为 $p\nmid m$，$\mu_m$ 在 $\kappa$ 中仍有 $m$ 个元素。平面指数取在 $\mathbb C/Ku$ 中，由出现的所有指数和它们的旋转像生成有限秩格 $\Lambda$。

以 $F_g,G_g$ 为未知列的两个层，$g\in H$。以下先把前篇的端点量投影，仍记为 $F_g,G_g$。母图的两层端点方程给出如下矩阵的前 $2m$ 行，
```math
 \begin{aligned}
 X^{-\pi(g b)}F_g+X^{-\pi(g\bar b)}G_g
                          +X^{\pi(g c)}\sum_i F_{g\rho r_i},\\
 X^{-\pi(g b)}F_g+X^{-\pi(g\bar b)}G_g
                          +X^{\pi(g c)}\sum_i G_{g\bar\rho \bar r_i}.
 \end{aligned}                                                    \tag{3}
```
对所有 $g_0\in H$ 及 $t=L,2L,3L,4L,\ L=f/5$，按照[频率约束](lift.md)再加上行
```math
             a_t\sum_{y\in\mu_f} y^t F_{g_0\rho y}
               -b_t\sum_{y\in\mu_f}y^t G_{g_0\bar\rho y}.           \tag{4}
```
此处 $a_t,b_t\in\mathcal O$ 为前篇的 $A_t,\bar A_t$ 同时除以其中赋值较小者，故至少一个在 $\kappa$ 中非零。记增广后的长方形矩阵为 $M$，列数为 $2m$。

对每个 $h\in H$，以 $h(v_0v_1)$ 的无向方向建立这些方程，并约去目标端点量的首个单项式。只有 $h$ 及 $hS$ 两行的三角形在此方向提供边，且提供同一条有向边，(4) 的右端全是零。故有
```math
            M W_h=(1-X^{h v}) e_h,\qquad
            W_h\in\mathcal O[\Lambda]^{2m}.                       \tag{5}
```
这里 $e_h$ 在 (3) 的 $g=h$ 两行取 1，其余取零。

## 3. 特征 $p$ 下的秩

把所有平移单项式代为 1 并在 $\kappa$ 中约化，得 $M_0$。下面证明两点。

1. $2m-\operatorname{rank}M_0\le2f$。
2. 可以选一行泛函 $\lambda$ 使 $\lambda M_0=0$ 且对每个 $h\in H$ 有 $\lambda(e_h)\ne0$。

在 $\kappa$ 中取频率 $j\bmod m$，用 $\sum_g g^j F_g$ 和 $\sum_g g^j G_g$ 作坐标。令
```math
            C_j=\sum_i r_i^{-j},\qquad Z=\rho^{-j}.
```
则 (3) 的矩阵分解成
```math
                    \begin{pmatrix}
                       1+Z C_j &1\\
                       1&1+Z^{-1}C_{-j}
                    \end{pmatrix}.                               \tag{6}
```
$C_j$ 先作为代数整数计算再作约化。对于 $j$ 不模 $f$ 同余于 $L,2L,3L,4L$ 的情形，$C_j$ 和 $C_{-j}$ 在特征零中非零。因为五个单位根的和消失只能是正五边形，且 $r_i$ 生成 $\mu_f$。在 $\mathbb Q(\mu_f)$ 内任一个这样的数其范数绝对值至多为 $5^{\varphi(f)}<p$，故约化后也都非零。式 (6) 的行列式乘 $Z$ 为
```math
                         C_j Z^2+C_j C_{-j} Z+C_{-j}.
```
固定 $j\bmod f$ 时，$Z$ 给出 $d$ 个不同值，因为 $\rho^f$ 阶为 $d$。所以此剩余类中至多两个频率有核，每个至多一维。

若 $j\equiv t\bmod f$，其中 $t=L,2L,3L,4L$，则 $C_j=C_{-j}=0$。把 (4) 乘 $g_0^j$ 后对 $g_0$ 求和，再除以 $f$，给出此频率的一行
```math
                                (a_t Z,\ -b_t Z^{-1}).
```
结合 (6) 的行 $(1,1)$，只有 $a_t Z^2+b_t=0$ 才有非零核。这还是至多两个频率，核至多各一维。对 $f$ 个剩余类求和即得第一点。

最后取 $j\equiv0\bmod f$，此时 $C_j=C_{-j}=5$，$Z$ 可遍历全部 $d$ 次单位根。取引理给出的那个根，(6) 的行列式为零，左核含
```math
                         \big(1,-(1+5Z)\big).
```
结合此频率的行变换，并给 (4) 取零权重，这就是所求的 $\lambda$，因为 $\lambda(e_h)=-5Z h^j\ne0$。


## 4. 局部高度矛盾

在 $\mathcal O[\Lambda]$ 中对剩余域为 $\kappa$、所有 $X^w$ 取 1 的极大理想作局部化。取 $M_0$ 的一个满秩子式，设大小为 $s$。把 $\lambda$ 的系数任意提升至 $\mathcal O$，在 $M$ 的行中按提升后的系数线性组合出一行 $R$。它在剩余域内是零行，在每个 $e_h$ 上却取单位值。

该 $s$ 阶子式在局部环里可逆。用这些行消掉 $R$ 在所选 $s$ 列中的所有元素。因为被消的元素都在极大理想里，所用行倍数也在极大理想里。因此新行在每个 $e_h$ 上的值仍是单位。由 (5)，新行剩余的 $2m-s$ 个元素生成的真理想 $J$ 包含全部
```math
                                1-X^{h v}\quad(h\in H).
```

这些 $hv$ 的有理秩为 $\varphi(m)$，因为 $\mathbb C/Ku$ 仍是 $K$ 向量空间且 $v\ne0$。于是 $J$ 高度至少是 $\varphi(m)$。例如可将所生成的子格取 Smith 标准形，得到 $\varphi(m)$ 个不同变量的 $1-X_j^{n_j}\in J,\ n_j>0$，它们构成正则序列。另一方面，克鲁尔高度定理及第 3 节给出
```math
               \operatorname{ht}J\le 2m-s\le2f<\varphi(m).
```
矛盾，定理得证。

这一步的局部消元可与[保向变换的障碍](../../../oddsmall/orientation.zh.md)第九节的模素数加强版比较。这里选用的素数来自商群阶及 $Z^2+5Z+1$，无需假设在 7 处没有重根。
