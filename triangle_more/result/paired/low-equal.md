# 两个相同比值下的内层排除

> 研究稿，未经同行评审 · [结果导读](../../../RESULTS.md) · [复核范围](../../../VERIFICATION.md) · [在先工作](../../../PRIOR-ART.md)

**定理。** 沿用[外层半径界](peak-equal.md)的记号，若 $v=w,\ N\ge16$，即使 $M\le1/\sqrt3$ 也不可能七等分。

这与外层半径界合并，排除了 $v=w$ 及 $v=w^{-1}$ 的所有同阶 $N\ge16$ 情形。

## 1. 选取角度小的顶点

置 $M_0=1/\sqrt3$，假设 $M\le M_0$。有
```math
 \begin{aligned}
      F&=P-1,\qquad z=1+d,\qquad z'=1+e,\\
      U&=a(F+z)\cup b(F+z'),\qquad B=U\cup vU .
 \end{aligned}
```
每一份的直径至多为 $2M_0=\sqrt3-M_0$。与[外层篇](peak-equal.md)第 1 节相同，有
```math
        |p|<M_0,\quad |1+p|>M_0,\quad
        \Re p+\sqrt3|\Im p|<0
                 \quad\Longrightarrow\quad p\in\operatorname{int}F .       \tag{1}
```
两条边射线上 $0<t<M_0$ 的点 $p=tE(150^\circ),tE(210^\circ)$ 满足前两式，因而其内侧的充分小邻域在 $F$ 内部。这里 $E(t)$ 表示辐角为 $t$ 的单位复数。

可选取 $z,z'$ 中至少一个不为零且辐角的绝对值不大于 $30^\circ$。若 $0\in P$，则 $|1-z|\le M_0,\ |z|\le M_0$，故 $\Re z\ge1/2$ 或 $\Re z<1/2$ 时分别由两个圆盘可知 $|\Im z|\le(\Re z)/\sqrt3$。具体地，第一种情况用 $(\Re z)^2+(\Im z)^2\le 1/3$；第二种情况用 $(1-\Re z)^2+(\Im z)^2\le1/3$，以及 $1/3-(1-t)^2\le t^2/3$ 对 $t\le1/2$ 成立。

若 $0\notin P$，则 $0\in F+z$ 或 $0\in F+z'$。非零的对应顶点由 $F$ 所在的角域立即给出所需辐角条件。如果对应顶点为零而另一对不含 0，则在原点邻域内只有顶角为 $60^\circ$ 的两个角域，无法覆盖邻域。两个顶点不可能同时为零，因为 $d\ne e$。

交换两对、取共轭、同时交换两对内的先后次序后，令
```math
      z=mE(\alpha),\quad 0<m\le M_0,\quad 0\le\alpha\le30^\circ,\qquad
      v=g E(2h),\quad g^3=1,\quad 0<h<30^\circ.
```
最后的严格角度界因为 $v$ 的阶不被 3 整除，且 $v\ne-1$。

## 2. 射线交点给出第二个上界

置 $u=30^\circ+h$。与[外层篇](peak-equal.md)第 2 节相同，作交点
```math
 x=z+t_+ E(150^\circ)= E(2h)\big(z+t_- E(210^\circ)\big),\qquad
       t_\pm=\frac{2m\sin h\cos(u\mp\alpha)}{\sin(60^\circ+2h)}.
```
此时 $u+\alpha<90^\circ,\ u-\alpha\ge h$，故
```math
             0<t_-\le t_+\le m\frac{\sin(2h)}{\sin(60^\circ+2h)}<M_0 .
```
两条边段仍然在交点横截。[外层篇](peak-equal.md)第 3 节的旋转反号论证只用三重对称和这次横截，不用 $M>M_0$，因此有
```math
 \frac{m^2}4
    \left(\frac{\cos^2\alpha}{\sin^2u}
             +\frac{3\sin^2\alpha}{\cos^2u}\right)
         = |x|^2\le R_c^2\le 0.5011^2,\qquad
            R_c=\frac1{2\cos(180^\circ/(3N))}.                   \tag{2}
```
这里等式直接用交点的坐标式求平方和。

同一反号论证还有下面的推论。若 $aY,aE(2h)Y$ 都在 $U$ 内部，则
```math
                         aE(360^\circ/N)Y\notin\operatorname{int}U . \tag{3}
```

## 3. 与一条边相切的圆

定义
```math
 C=\cos(60^\circ-\alpha),\qquad D=\cos(60^\circ+\alpha),\qquad
          \phi_0=\arccos(D/C)-60^\circ .
```
先取半径 $mC$。对 $0\le t\le60^\circ$ 的任意一段弧
```math
         \phi_0\le\phi\le\phi_0+t,\qquad p=mC E(\phi)-z ,
```
角域的两个闭不等式都成立，因为
```math
        C\cos(\phi-60^\circ)\le C,\qquad
        C\cos(\phi+60^\circ)\le D .
```
第二式用到了 $-60^\circ\le\phi_0\le30^\circ$。第一式可能在 $60^\circ$ 处相切。

又有 $\alpha-60^\circ\le\phi_0\le\alpha$。后一个不等式来自 $D\ge0,\ C\le1$。前一个可由
```math
   C\cos\alpha-D=
     -\tfrac12\cos\alpha(1-\cos\alpha)
      +\tfrac{\sqrt3}2\sin\alpha(1+\cos\alpha)\ge0
```
得到。因此 $|\phi-\alpha|\le60^\circ$，从而
```math
                    |p|^2\le m^2(1+C^2-C)<M_0^2.
```
和外层篇一样，$|1+p|$ 的最小值在弧的某一端取得。左端在边射线上，严格满足 $|1+p|>M_0$，因 $mC<m$，这里 $p\ne0$。第 4 节将验证，对每一组参数，可以取
```math
               \max(2h,22.5^\circ)\le t\le60^\circ
```
使右端同样满足 $|1+p|>M_0$。

于是可把圆半径略缩小，再将起始辐角略增大，使整段弧上的两个角域不等式也都严格成立。确实，缩小半径就保证第一式严格。第二式右端非负，增大辐角即可令左端严格小于右端，即使 $D=0$ 也成立。另两个严格不等式在紧弧上有正裕量。由 (1)，这样就得到 $a^{-1}\operatorname{int}U$ 中一段角度为 $t$ 的闭弧。取它的起点为 $Y$，则 $E(2h)Y,E(360^\circ/N)Y$ 也都在弧上，违反 (3)。

## 4. 右端的短区间核验

以下核验只用 2500 个有理矩形。[复算代码](low-equal.py)只需 Python 3.10 以上标准库。运行时请保留断言。

令 $s=m\cos\alpha,\ X=\sqrt{\sqrt3\tan\alpha}\in[0,1]$。由 $m\le M_0$ 及 (2)，
```math
        s^2\le\min\left(\frac1{3+X^4},
              \frac{4(0.5011)^2}{1/\sin^2 u+X^4/\cos^2u}\right).
```
又有
```math
 z=s(1+\mathrm i X^2/\sqrt3),\qquad
       mCE(\phi_0+60^\circ)=s\left(\frac{1-X^2}2+\mathrm i X\right).
```
故弧右端 $1+p=1-sA+\mathrm i s B$，其中令 $\lambda=60^\circ-t$ 后
```math
  A=1-\frac{1-X^2}2\cos\lambda-X\sin\lambda,\qquad
  B=X\cos\lambda-\frac{1-X^2}2\sin\lambda-X^2/\sqrt3 .
```

取 $h_0\le h\le h_1,\ t=2h_1$，所用端点依次为 $0,27,28,29,29.5,30$ 度。每行均有 $t\ge22.5^\circ$。把 $X$ 的区间等分为 500 段，逐段记端点为 $l,r$。令 $S_+,C_+$ 分别为 $\sin(30^\circ+h_1),\cos(30^\circ+h_0)$ 的上界，$s_-,s_+$ 为 $\sin\lambda$ 的下上界，$c_-$ 为 $\cos\lambda$ 的下界。用
```math
 \begin{aligned}
 T_0&=\min\left(\frac1{3+l^4},
              \frac{4(0.5011)^2}{1/S_+^2+l^4/C_+^2}\right),\\
 A_0&=1-\frac{1-r^2}2c_- -l s_-,\\
 B_0&=\max\left(0,l c_- -\frac{1-l^2}2 s_+ - r^2/1.73205\right),
                 \qquad Q=A_0^2+B_0^2 .
 \end{aligned}
```
于是 $s^2\le T_0,\ A\le A_0,\ |B|\ge B_0$。核验
```math
 A_0>0,\qquad A_0^2T_0<1,\qquad Q^2 T_0<A_0^2,\qquad
        G=(2+3QT_0)^2-36 A_0^2 T_0>0 .
```
由前两式有
```math
 |1+p|^2\ge(1-sA_0)^2+s^2 B_0^2=1-2sA_0+s^2Q .
```
第三式保证右端对 $0\le s\le\sqrt{T_0}$ 递减。末式保证即使在 $s=\sqrt{T_0}$ 处也严格大于 $1/3$，如所需。

程序用 $3.14159265358<\pi<3.14159265360$。正弦上界用 21 次泰勒截断，余弦下界用 18 次截断，正弦下界用三次截断，均由交错级数余项保证。各行输出如下。

| $h_0$ | $h_1$ | 小区间数 | $\lfloor 10^6\min G\rfloor$ |
|---:|---:|---:|---:|
|0|27|500|230816|
|27|28|500|387648|
|28|29|500|191204|
|29|29.5|500|142488|
|29.5|30|500|46785|

由此第 3 节所需的严格不等式全部成立，定理得证。
