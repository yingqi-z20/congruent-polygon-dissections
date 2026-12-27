# 两个相同比值下的外层半径界

> 研究稿，未经同行评审 · [结果导读](../../../RESULTS.md) · [复核范围](../../../VERIFICATION.md) · [在先工作](../../../PRIOR-ART.md)

本篇接续[两对放置的最外层](../../../triangle7/peaks.md)。相对角度取值不需要逐一枚举，绝对辐角以及原型的连通分支数均无需限制。

**定理。** 在所引篇的假设下，若 $v=w$，且这个公共比值的阶 $N\ge16$，则
```math
                           M\le 1/\sqrt3 .
```

本篇用度数表示角。为方便，令 $E(t)=\exp(2\pi\mathrm i t/360^\circ)$，并记
```math
 F=P-1,\qquad z=1+d,\qquad z'=1+e,\qquad
 U=a(F+z)\ \cup\ b(F+z').
```
七份由 $P,\omega P,\omega^2P$ 及 $U,vU$ 中的各两份组成。它们的内部两两不交，且 $U\cup vU$ 关于原点三重对称。仍假设 $N$ 为偶数且不被 3 整除。

## 1. 两条强制边段

反设 $M>1/\sqrt3$。由所引篇第 2、6 节，交换两对、取共轭、在两对中同时交换次序后，可令
```math
 \begin{gathered}
 \theta=60^\circ-\arccos(1/(2M)),\qquad 0<\theta<30^\circ,\\
 z=ME(\alpha),\qquad 0\le\alpha\le60^\circ-\theta,\qquad
 v=gE(2h),\quad g\in\{1,\omega,\omega^2\},\quad 0<h\le\theta .
 \end{gathered}                                                    \tag{1}
```
事实上，$|z|=M$ 和 $|\arg z|\le60^\circ-\theta$ 与在每一对中谁先放置无关。因 $az,avz$ 的辐角模 $120^\circ$ 后都落在 $[-\theta,\theta]$，可使 $v$ 的辐角模 $120^\circ$ 后是正增量 $2h$。

令
```math
             L=2M\sin\theta,\qquad D_0=\sqrt3-L .
```
每一份直径至多为 $D_0$。只需考察 $a(F+z)\subseteq T\cap\{|x|\le M\}$，后者的边界由圆弧和弦段组成，故是所含圆弧的凸包。在这些圆弧上，两点的较小圆心角至多为 $120^\circ+2\theta$。于是直径至多
$2M\sin(60^\circ+\theta)=D_0$。

若
```math
  |p|<L,\qquad |1+p|>M,\qquad
                \Re p+\sqrt3|\Im p|<0,                            \tag{2}
```
则 $p\in\operatorname{int}F$。的确，$L<1$，所以 $1+p\in\operatorname{int}T$。此点在后四份以外，且到另两个大顶点的距离均大于 $D_0$。各不等式都严格，故内点结论成立。

沿 $p=tE(150^\circ)$ 和 $p=tE(210^\circ)$，对 $0<t<L$ 均有 $|1+p|>M$，因为边上第一个模长 $M$ 的点对应 $t=L$。这两段都在 $F$ 中，且其内侧的充分小邻域在 $F$ 的内部。这里没有假定两条边段之间的整个三角形均在 $F$ 中。

## 2. 两条射线的交点

由 $az,avz$ 所受的边界限制，$avz$ 的辐角模 $120^\circ$ 后的代表 $\epsilon$ 满足
```math
                         2h-\theta\le\epsilon\le\theta.
```
对 $av(z+LE(150^\circ))$ 使用 $T$ 的上侧支撑线，即把其与 $avz$ 共同转过适当的 $120^\circ$ 整数倍后，取法向 $E(60^\circ)$ 的投影，得
```math
 f(\epsilon):=M\cos(60^\circ-\epsilon)+L\sin(\alpha-\epsilon)\le1/2 .
```
若 $\alpha>\theta$，则在上述整个区间中两项非负，$f$ 凹，且 $f(\theta)>1/2$，故 $f(2h-\theta)\le1/2$。代入 $L$ 及 $1/2=M\cos(60^\circ-\theta)$ 后得到
```math
 \sin(\alpha+\theta-2h)
       \le \sin(60^\circ-h)\frac{\sin(\theta-h)}{\sin\theta}
                    \qquad(\alpha>\theta).                      \tag{3}
```
特别地，总有 $\alpha<60^\circ-h$。否则由 (1) 有 $\theta=h,\ \alpha>\theta$，与 (3) 矛盾。

令 $u=30^\circ+h$。考虑交点
```math
 x=z+t_+ E(150^\circ)
   =E(2h)\big(z+t_- E(210^\circ)\big),\qquad y=E(-2h)x .
```
由两条直线的方向可直接解得
```math
         t_\pm=\frac{2M\sin h\cos(u\mp\alpha)}{\sin(60^\circ+2h)} .
```
我们证明
```math
                             0<t_-\le t_+< L .                   \tag{4}
```
前两项来自 $\alpha<60^\circ-h$。最后一项等价于
```math
      \cos(u-\alpha)<\sin(60^\circ+2h)\frac{\sin\theta}{\sin h}.
                                                                    \tag{5}
```
置 $\Delta=\theta-h$。若 $\alpha\le\theta$，左端至多为
$\cos(30^\circ-\Delta)\le\cos30^\circ+\tfrac12\sin\Delta$。
右端严格大于
```math
 \cos30^\circ\left(1+\cos\theta\frac{\sin\Delta}{\sin h}\right),
```
因为 $\sin(60^\circ+2h)>\cos30^\circ$ 且
$\sin\theta-\sin h\ge\cos\theta\sin\Delta$。故此时 (5) 成立。

若 $\alpha>\theta$，写 $X=\alpha+\theta-2h$。则 $0<X<60^\circ$，由 (3) 有
```math
 \begin{aligned}
  \cos(u-\alpha)&=\cos(30^\circ+\Delta-X)\\
   &\le\cos30^\circ+
           \sin(30^\circ+\Delta)\sin(60^\circ-h)
                             \frac{\sin\Delta}{\sin\theta}\\
   &\le\cos30^\circ+\frac34\frac{\sin\Delta}{\sin\theta}.
 \end{aligned}
```
仍比刚才给出的右端严格下界小或相等，故 (5) 及 (4) 得证。

## 3. 两个邻接点带来的旋转条件

以下简单观察也用于最后一节。设某点 $Y$ 可由一开集中的点趋近，该开集上
```math
                       aY,\quad aE(2h)Y\in \operatorname{int}U.    \tag{6}
```
则 $g\ne1$，且
```math
 \begin{split}
        |Y|&\le R_c=\frac1{2\cos(180^\circ/(3N))},\\
        aE(360^\circ/N)Y&\notin\operatorname{int}U .                \tag{7}
 \end{split}
```
第一句因 $U$ 与 $vU$ 内部不交。证明 (7) 时只须看开集内避开所有相关边界的点。置 $X=avY$，则 $X\notin U,\ g^{-1}X\in U$。由 $U\cup vU$ 的三重对称，
```math
  J(Z)=1_U(g^{-1}Z)-1_U(Z)\qquad\text{满足}\qquad J(vZ)=-J(Z).
```
由于 $J(X)=1$，每个 $v^{2j}X\notin U$，每个 $v^{2j+1}X\in U$。因此 $X$ 的整条 $\mu_{3N}$ 轨道都在 $T$，给出半径界。又 $v$ 的奇次幂中有 $E(360^\circ/N)$，故 $aE(360^\circ/N)Y\notin U$。取极限便是 (7)。

由 (4)，上一节的 $y$ 可作为这里的 $Y$。的确，两条射线在各自边段的内部横截，其两侧各指定一个开半平面后仍有公共的开角。第 1 节保证交点在满足 (6) 的开集的闭包中。

写
```math
                 x=r E(\gamma+h),\qquad y=r E(\gamma-h).
```
将两直线交点的坐标转过 $-h$，由两条直线的法向投影得
```math
 r\sin u\cos\gamma=\tfrac12 M\cos\alpha,\qquad
 r\cos u\sin\gamma=\tfrac{\sqrt3}2 M\sin\alpha .
```
所以
```math
 \begin{gathered}
  0\le\gamma<60^\circ,\qquad
  \tan\gamma=\sqrt3\tan u\tan\alpha,\\
  \frac1{R_c^2}\le\frac1{r^2}
   =\frac4{M^2}
      \left(\sin^2u\cos^2\gamma+
               \tfrac13\cos^2u\sin^2\gamma\right)
                         <1+8\cos^2\gamma .                        \tag{8}
 \end{gathered}
```
角度界用 $\alpha<90^\circ-u$。最后一个不等式用 $M>1/\sqrt3$ 及 $u\le60^\circ$，括号对 $\sin^2 u$ 递增。

## 4. 强制圆弧

由 $y$ 出发，下面这个开弧在 $a^{-1}\operatorname{int}U$ 内。
```math
    r E(\phi),\qquad
        \gamma-h<\phi<\gamma-h+\min(2h,120^\circ-2\gamma).         \tag{9}
```

对此取 $p=rE(\phi)-z$ 并检验 (2)。先看从 $\gamma-h$ 到 $\gamma+h$ 的闭区间。两端都有 $|p|<L,\ |1+p|>M$，因为 $t_+,t_-$ 都严格介于 0 与 $L$ 之间。两式在整个闭区间成立。事实上，$\phi-\alpha$ 在 $(-180^\circ,180^\circ)$ 内，故 $|p|$ 的最大值在端点取得；同样 $\arg(1-z)\in(-90^\circ,0]$，$\phi\in(-30^\circ,90^\circ)$，$|1+p|$ 的最小值也在端点取得。

最后一个角域条件等价于
```math
      r\cos(\phi\pm60^\circ)<M\cos(\alpha\pm60^\circ).
```
加号式在左端 $\phi=\gamma-h$ 取等号，随后严格成立。减号式在 $\gamma+h$ 取等号，因此当
$\phi<\min(\gamma+h,120^\circ-\gamma-h)$ 时严格成立。由此得到 (9)。

由 (7) 的第二式，必有
```math
               \min(2h,120^\circ-2\gamma)\le360^\circ/N .          \tag{10}
```
然而 $2h$ 是 $120^\circ/N$ 的正奇数倍，倍数不被 3 整除。这由 $v=E(360^\circ j/N)$ 且 $\gcd(j,N)=1$ 得到。若 $2h\le360^\circ/N$，则 $h=60^\circ/N\le3.75^\circ$。此时由 (8) 中的等式，
```math
        1/r^2\le 4\sin^2(33.75^\circ)/M^2 < 3.71 ,
```
而 $1/R_c^2\ge4\cos^2(3.75^\circ)>3.98$，矛盾。故
```math
                       \gamma\ge\gamma_*:=60^\circ-180^\circ/N.
```

当 $N\ge26$ 时，$\gamma_*>52.5^\circ$，式 (8) 右端不超过
$1+8\cos^2(52.5^\circ)<3.97$，不可能。

对剩下的 $N=16,20,22$，若 $u\le\gamma_*$，式 (8) 中的括号对 $\gamma$ 递减，对 $u$ 递增。取两者都等于 $\gamma_*$，得
```math
                 1/r^2<4\sin^2(2\gamma_*)
                         \le4\sin^2(97.5^\circ)<3.94 .
```
也不可能。由于 $g\ne1$，可写 $h=|180^\circ j/N-60^\circ|$，其中 $N/6<j<N/2,\ \gcd(j,N)=1$。这里 $j$ 表示辐角绝对值对应的正数。故 $u>\gamma_*$ 只能是 $N=16,\ j=3$。

## 5. 十六阶的最后一种角度

这一步也可直接引用[两对放置的整数区间复核](../../../triangle7/ratios.md)。以下给出不依赖程序的短证。

此时
```math
            h=26.25^\circ,\qquad u=56.25^\circ,\qquad M<0.6015 .
```
模长界来自 $M\le1/(2\sin u)$。由上节 $\gamma\ge48.75^\circ$，且 $\gamma<51.5^\circ$。否则在 (8) 的等式中用 $M>1/\sqrt3,\ \gamma\ge51.5^\circ$ 得到 $1/r^2<3.972$，违反下界。再由正切式得到
```math
                            23^\circ<\alpha<26^\circ .
```

令 $C=\cos(60^\circ-\alpha)$。取 $s$ 略小于 $MC$，考虑
```math
         p=sE(\phi)-z,\qquad \alpha\le\phi\le\alpha+52.5^\circ .
```
对这段闭弧，(2) 的角域条件严格成立。确实，$s\cos(\phi-60^\circ)\le s<MC$，而 $s\cos(\phi+60^\circ)\le s\cos(\alpha+60^\circ)<M\cos(\alpha+60^\circ)$。

其余两个严格条件只须在 $s=MC$ 上核验，随后由连续性可将 $s$ 缩小少许。和上节一样，$|p|$ 及 $|1+p|$ 的最不利值均在右端取得。令 $t=52.5^\circ$，则
```math
       |p|^2/M^2\le 1+C^2-2C\cos t<0.69
                       < (2\sin h)^2\le L^2/M^2 .
```
第二个条件是
```math
 J(M,\alpha)=1-2M\cos\alpha+2MC\cos(\alpha+t)
                      +M^2(C^2-2C\cos t)>0 .
```
它随 $M$ 递减。对角度的导数去掉正因子后是
```math
      \sin\alpha+\sin(60^\circ-2\alpha-t)
                     +M\sin(60^\circ-\alpha)(C-\cos t)
       < 0.439-0.622+0.602^2(0.830-0.608)<0 .
```
又 $J(0.6015,26^\circ)>0.0009$。例如取
$\cos26^\circ<0.8988,\ \cos34^\circ>0.8290,\ \cos78.5^\circ>0.1993,\ \cos52.5^\circ<0.6088$
即得。这里 $C^2-2C\cos t$ 随 $C$ 递增。

故整段弧都满足 (2)。把 $Y=sE(\alpha)$ 代入 (6)，因 $2h=52.5^\circ$，两点都在指定的内部。可是 $360^\circ/N=22.5^\circ$ 也在这段转角内，违反 (7)。所有情况均已排除。

文中有限个三角函数粗界可用
$3.14159265358<\pi<3.14159265360$
配合正弦和余弦的交错级数逐一核验。将角度约到第一象限，用至二十次项的截断，保留下一项的绝对值作为余项界即可。
