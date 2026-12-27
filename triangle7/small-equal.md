# 两对旋转比相同，阶数为八、十、十四时的外层排除

> 研究稿，未经同行评审 · [结果导读](../RESULTS.md) · [复核范围](../VERIFICATION.md) · [在先工作](../PRIOR-ART.md)

**定理。** 沿用[同角比外层篇](../triangle_more/result/paired/peak-equal.md)的假设，若公共旋转比的阶为 $N=8,10,14$，则 $M\le1/\sqrt3$。与该篇的结论合起来，这就处理了所有偶数阶 $N\ge8,\ 3\nmid N$。本证明不需要分割参数的区间穷举。

## 1. 强制交点的约束

反设 $M>1/\sqrt3$。同角比外层篇第 1 至 3 节在使用 $N\ge16$ 前得到的式 (1) 至 (8) 仍适用。这里回顾要用的结论。记
```math
 \begin{gathered}
   E(t)=\exp(\mathrm i\pi t/180),\quad
   \theta=60^\circ-\arccos(1/(2M)),\quad L=2M\sin\theta,\\
   F=P-1,\quad z=M E(\alpha),\quad
   U=a(F+z)\cup b(F+z'),\quad v=g E(2h),\quad g^3=1,\\
   0\le\alpha\le60^\circ-\theta,\qquad 0<h\le\theta<30^\circ,
   \qquad u=30^\circ+h .
 \end{gathered}
```
角度均按度数表示。若
```math
         |p|<L,\quad |1+p|>M,\quad
                \Re p+\sqrt3|\Im p|<0,                            \tag{1}
```
则 $p\in\operatorname{int}F$。若 $aY,aE(2h)Y$ 都在 $U$ 的内部，则
```math
                        a E(360^\circ/N)Y\notin\operatorname{int}U.       \tag{2}
```
相交的强制边段给出 $g\ne1$。令 $R_c=1/(2\cos(60^\circ/N))$，该交点的模长至多 $R_c$。其坐标及同角比外层篇式 (10) 给出
```math
 \begin{aligned}
     M^2 D(\alpha)&\le4R_c^2,\qquad
     D(\alpha)=\frac{\cos^2\alpha}{\sin^2u}
                       +\frac{3\sin^2\alpha}{\cos^2u},\\
     \tan\gamma&=\sqrt3\tan u\tan\alpha,\quad 0\le\gamma<60^\circ,\\
     \min(2h,120^\circ-2\gamma)&\le360^\circ/N .
 \end{aligned}                                                       \tag{3}
```
式 (10) 的证明只使用 $0<h\le\theta<30^\circ$ 及上述旋转条件，与阶数下界无关。

若用 $360^\circ j/N$ 表示公共比的最小绝对辐角，则 $j$ 与 $N$ 互素，由 $g\ne1$ 有 $N/6<j<N/2$ 及 $h=|180^\circ j/N-60^\circ|$。只剩 $(8,3),(10,3),(14,3),(14,5)$。因为 $u>30^\circ$，$D$ 在 $0\le\alpha<60^\circ$ 上递增，故
```math
       M\le2R_c\sin u,\qquad D(\alpha)<12R_c^2.
```
在 $(14,5)$ 时第一界小于 $0.565<1/\sqrt3$，直接矛盾。其余三项用下列数值，均保留严格余量。

| $(N,j)$ | $u$ | $\alpha_0$ | $D(\alpha_0)$ 大于 | $12R_c^2$ 小于 | $M$ 小于 |
|---|---|---|---|---|---|
| $(8,3)$ | $37.5^\circ$ | $25^\circ$ | 3.067 | 3.053 | .615 |
| $(10,3)$ | $36^\circ$ | $25^\circ$ | 3.196 | 3.034 | .592 |
| $(14,3)$ | $360^\circ/7$ | $29^\circ$ | 3.065 | 3.017 | .640 |

最后一行的模长界改用 $M\le1/(2\cos(60^\circ-h))$，这是 $h\le\theta$ 的结果。表中均有 $\alpha<\alpha_0$。当 $(N,j)=(14,3)$，还因 $2h>360^\circ/N$ 而有 $\gamma\ge60^\circ-180^\circ/14>47^\circ$。若 $\alpha\le26^\circ$，则由式 (3) 有 $\gamma<46.66^\circ$，故 $\alpha>26^\circ$。

## 2. 直接找出一条强制弧

令 $C=\cos(60^\circ-\alpha)$，按下表选取 $t$ 与 $M_0$。

| 阶数 | $\alpha$ 所在区间 | $t$ | $M_0$ |
|---|---|---|---|
| 8、10 | $[0,25^\circ]$ | $45^\circ$ | .615 |
| 14 | $[26^\circ,29^\circ]$ | $43^\circ$ | .640 |

要证明当 $s$ 略小于 $MC$ 时，
```math
                  p=s E(\alpha+\beta)-z
                        \qquad (0\le\beta\le t)                  \tag{4}
```
整段都满足式 (1)。角域条件等价于
```math
         s\cos(\alpha+\beta\pm60^\circ)< M\cos(\alpha\pm60^\circ).
```
减号式因 $s<MC$ 成立。加号式用 $\alpha<30^\circ$ 以及余弦在相应区间递减。

余下两个距离条件先在 $s=MC$ 核验。此时 $|p|$ 随 $\beta$ 递增，$|1+p|$ 随 $\beta$ 递减。后者可由 $1-z$ 的辐角在 $(-90^\circ,0]$ 以及 $\alpha+t<90^\circ$ 得到。因此只需检验 $\beta=t$。

第一项为
```math
          |p|/M=\sqrt{1+C^2-2C\cos t}<2\sin\theta=L/M .
```
根号内是 $C$ 的凸二次式，取表中两端即可。首行左端小于 .738，右端大于 .825。次行左端小于 .694，右端大于 .728。右端均用 $M=M_0$ 给下界。

第二项等价于
```math
 Q(M,\alpha)=1-2M\big(\cos\alpha-C\cos(\alpha+t)\big)
                         +M^2(C^2-2C\cos t)>0.
```
此式随 $M$ 递减，因此以下固定 $M=M_0$。对 $\alpha$ 以弧度求导，除去 $2M$ 后得
```math
 \begin{aligned}
 Q'/(2M)&=\sin\alpha+\sin(60^\circ-2\alpha-t)
                      +M\sin(60^\circ-\alpha)(C-\cos t),\\
 Q''/(2M)&=\cos\alpha-2\cos(60^\circ-2\alpha-t)
                      +M(1+C\cos t-2C^2).
 \end{aligned}
```

首行 $C\ge1/2$，故
```math
 Q''/(2M)\le1-2\cos35^\circ+.615(1+\cos45^\circ/2-1/2)<0 .
```
直接计算 $Q(.615,0)>.031,\ Q(.615,25^\circ)>.045$，由凹性即可。次行用
```math
 Q'/(2M)\le\sin29^\circ-\sin35^\circ+
              .640\sin34^\circ(\cos31^\circ-\cos43^\circ)<0,
                 \qquad Q(.640,29^\circ)>.006 .
```
故两行的距离条件都严格成立。由紧性，把 $s$ 略缩小仍成立，证得式 (4)。

两行均有 $2h,360^\circ/N\le t$。取 $Y=s E(\alpha)$，则 $aY,aE(2h)Y,aE(360^\circ/N)Y$ 都在 $U$ 内部，违反式 (2)。定理得证。

所有小数均可按有理数复核。将角约到第一象限，取 $3.14159265358<\pi<3.14159265360$ 后对正余弦使用至 20 次项的 Taylor 多项式及下一项余量即可。全篇最小的表值余量超过 $10^{-5}$，不依赖末位舍入。
