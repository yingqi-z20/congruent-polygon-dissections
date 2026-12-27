# 奇异频率不能把七项分成三项和四项

> 研究稿，未经同行评审 · [结果导读](../../RESULTS.md) · [复核范围](../../VERIFICATION.md) · [在先工作](../../PRIOR-ART.md)

沿用[有限角工具](finite-tools.md)和[奇异频率的初步分型](finite-classes.md)中的记号和假设。正三角形七等分采用保向放置，$m>6,\ 6\mid m,\ D\not\equiv0,\ D(1)=0$。已选原型使前两个运动是恒等和绕母图中心的 $120^\circ$ 旋转。写 $s=\omega^2$。

**定理。** 若 $A(\ell)=0$，则 $u_i^\ell$ 全在 $\mu_6$ 中。因此 $m=6e,\ e\ge2,\ 3\nmid e$，且模 $m$ 的奇异频率恰有 $e,-e$ 两个。

取共轭可设 $\ell\equiv1\bmod3$。由初步分型定理 3，只须排除以 $\mu_6$ 为准的两类大小分别为 3 和 4 的情形。三项是一组等边三元组，四项是两对相反数。令
```math
       e=(m,\ell),\qquad 6f=m/e,\qquad c_i=u_i^\ell,\quad d_i=t_i/u_i.
```
这里 $3\nmid e,\ f\ge2$。把 $\ell$ 换成 $\ell(1+6a)$，仍是奇异频率。含 $1,\omega$ 的那一类不变，另一类的共同因子 $p$ 变为
```math
                              Y=p^{1+6a}.
```
因所有 $u_i$ 生成 $\mu_m$，有 $\langle p,\mu_6\rangle=\mu_{6f}$，故 $Y$ 取 $f$ 个不同值。以下在各次应用工具篇公式时，$c_i,E,Q,H_k,B_k$ 都使用相应的新频率。由一阶条件，每个类内分别有 $\sum c_i d_i=0$。

## 1. 伙伴在四项的类中

按下标排列，写成
```math
\begin{aligned}
 c&=(1,\omega,-1,-\omega,Y,Y\omega,Ys),\\
 u&=(1,\omega,-U,-\omega V,g,g\omega w_1,gsw_2).
\end{aligned}
```
这里 $g^\ell=p,\ U^\ell=V^\ell=(-1)^{\ell+1},\ w_j^\ell=1$。所以 $U,V,w_j\in\mu_{2e}$，特别地 $U,V\ne-1$。由各类的一阶条件，
```math
             d_2=x,\qquad d_3=-s x,\qquad
             d_{4+j}=a_0+b_0\omega^j\quad(0\le j\le2).
```
记
```math
\begin{aligned}
 T&=-\omega+U+sV,\quad L=U-V,\quad C=s-1,\quad P=T+CL=-\omega+sU+V,\\
 H&=g(1+s w_1+\omega w_2),\qquad J=g(1+\omega w_1+s w_2).
\end{aligned}
```
$T,P$ 都非零。两个单位复数之和为 $\omega$ 时只能是 $-1,-s$。若 $U+sV=\omega$，因 $U\ne-1$ 则 $U=-s$，这与 $U^\ell=(-1)^{\ell+1}$ 矛盾。交换 $U,V$ 排除 $P=0$。

若 $x=0$，用工具篇式 (4) 取 $k=1$，此处 $v_1$ 可直接取 $\bar d$。记 $a=\bar a_0,\ b=\bar b_0$，即得
```math
                           6Y b(aT-YJb)=0 .
```
若 $b=0$，按 $d_i$ 的值分组后组组抵消，违反工具篇式 (7)。否则因 $Y$ 有两个以上的值，$a=0$。用 $b_0$ 作尺度和朝向单位后仅末三项有非零平移，且都是单位根，违反工具篇周长引理。

下设 $x\ne0$，用 $f_k(x)$ 归一化 $v_k$，则
```math
 v_k=(0,0,1,-\omega,a_k+b_k,a_k+s b_k,a_k+\omega b_k)
```
其中 $a_k=f_k(a_0)/f_k(x),\ b_k=f_k(b_0)/f_k(x)$。先取 $k=1$，简记 $a=a_1,b=b_1$。直接有
```math
 B_1=T+YH,\quad E(v_1)=C+3Yb,\quad Q(v_1,v_1)=-2+6Yab,\quad
 H_1(v_1)=L+Y(Ha+Jb).
```
工具篇式 (4) 是关于 $Y$ 的二次式，左减右的常数项为 $-2P\ne0$。故只能 $f=2$。此时 $p$ 的阶为 4 或 12。必要时循环重排末三项，把 $p$ 换成 $p\omega^j$，重新按以上定义取各参数，便可设 $Y=\pm\mathrm i$。

取 $\tau=1+m/2=1+6e$，与 $m$ 互素且模 3 为 1。其作用固定 $U,V,w_j$ 并将 $g$ 变为 $-g$，因为 $g^{6e}=-1$。写 $a'=a_\tau,b'=b_\tau$。式 (4) 对 $1,\tau$ 分别比较常数项和一次项，得到
```math
\begin{aligned}
 3Jb^2=P,\qquad -3Jb'^2&=P,\\
 (3Tb-CH)a&=H+b(CJ+3L),\\
 (3Tb'+CH)a'&=-H+b'(-CJ+3L).
\end{aligned}                                                       \tag{1}
```
因此 $b'=\delta b,\ \delta^2=-1,\ b\ne0$。工具篇式 (5) 化为
```math
\begin{aligned}
 0={}&(T^2+H^2)(-2+3Y(ab'+a'b))\\
 &-(T-YH)(C+3Yb)(L+Y(Ha'+Jb'))\\
 &-(T+YH)(C+3Yb')(L-Y(Ha+Jb)).
\end{aligned}
```
在 $Y^2=-1$ 下取常数项，乘 $(3Tb-CH)(3Tb'+CH)$，按 (1) 消去 $a,a'$，再代入 $J=P/(3b^2), b'=\delta b,\ P=T+CL$。展开得到
```math
                      0=-18\delta T b^2(T^2+H^2)P .
```
这里原式对 $a,a'$ 是一次的，消去过程不需除以两项乘数。

于是 $H=ZT,\ Z^2=-1$。在 $Y=Z$ 时 $B_1=0$。用工具篇式 (6)，在频率 $\ell(1+6a)+1$ 分别取两个映射 $f_1,f_\tau$，右端所含的 $\widehat U_0$ 都在 3 的倍数频率处，故
```math
 H_1(v_1)=H_1(v_\tau)=0,\qquad
 Ta=L-ZJb,\quad Ta'=L-ZJb'.
```
将第一条 $a$ 的式子代入 (1) 中的相应方程，左减右成为 $-2ZP(b-ZC/3)/b$。所以 $b=ZC/3$。同样把 $H,J,Z$ 换成各自的负数，得到 $b'=-ZC/3$。这与 $b'^2=-b^2\ne0$ 矛盾。


## 2. 伙伴在三项的类中

这时交换各对内部的下标，可写
```math
\begin{aligned}
 c&=(1,\omega,s,Y,-Y,rY,-rY),\qquad r\in\{1,\omega,s\},\\
 u&=(1,\omega,sL,g,-gU,grV,-grW).
\end{aligned}
```
由 $g^\ell=p,\ L^\ell=V^\ell=1,\ U^\ell=W^\ell=(-1)^{\ell+1}$，有 $L,U,V,W\in\mu_{2e}$，且 $U,W\ne-1,\ U\ne -V$。各类的一阶条件给出
```math
                d_2=0,\qquad d_3-d_4=2x,\quad d_5-d_6=-2r^{-1}x.
```
若 $x=0$，违反工具篇式 (7)，故 $x\ne0$。仍以 $f_k(x)$ 归一化 $v_k$，得
```math
      v_k=(0,0,0,a_k+1,a_k-1,b_k-r,b_k+r).
```
这里 $a_k=f_k(d_{34})/f_k(x),\ b_k=f_k(d_{56})/f_k(x)$，且 $d_{ij}=(d_i+d_j)/2$。记
```math
              T=\omega(L-1),\qquad T'=1+U+r^2(V+W).
```
直接有
```math
 \begin{aligned}
 B_k&=\sigma_k(T)+Y\sigma_k(gT'),\\
 E(v_k)&=2Y(1-r^2),\qquad Q(v_k,v_k)=4Y(a_k-r^2b_k).
 \end{aligned}                                                     \tag{2}
```
而 $H_k(v_k)$ 是 $Y$ 的倍数。

若 $r=1$，且 $T,T'$ 不全为零，工具篇式 (4) 在某个 $B_1\ne0$ 处给出 $a_1=b_1$，即 $d_3=d_6,\ d_4=d_5$，违反工具篇式 (7)。若 $T=T'=0$，则 $L=1,\ 1+U+V+W=0$，四个单位根必分成相反对。由于 $U,W\ne-1$，有 $V=-1,\ U=-W$。实际朝向已是一个等边三元组和两对相反数，违反[初步分型定理 2](finite-classes.md)。

下设 $r\ne1$。若 $T\ne0$，在工具篇式 (4) 中约去 $Y$ 后比较常数项，得 $a_k=r^2 b_k$。若 $T=0$，则 $L=1$，把原型平移
```math
                            d_*=\frac{d_{34}-r d_{56}}{1-r},
```
所有 $d_i$ 同时减去 $d_*$。此时新的 $a_k,b_k$ 仍满足 $a_k=r^2 b_k$。前三项变为公共值，由 $1+\omega+s=0$ 和 $T=0$ 知它们对 $E,Q,H_k$ 均无贡献。工具篇式 (4)、(5) 在各 $v_k$ 中减掉任意常数列后仍成立。

写 $h_k=a_k$，末四项现在是
```math
                         h_k+1,\quad h_k-1,\quad r(h_k-1),\quad r(h_k+1).
```
于是 $Q(v_k,v_l)=0$，且
```math
 H_k(v_l)=Yg^k\big(\sigma_k(S) h_l+\sigma_k(1-U-V+W)\big),\qquad
                          S=1+U+V+W.
```
由 $E(v_1)\ne0$ 及式 (4)，有 $H_1(v_1)=0$。若 $S=0$ 则 $1+W=0$，故 $S\ne0$。得到
```math
                 h=h_1=\frac{U+V-1-W}{S},\qquad h_k=\sigma_k(h).
```
后一式用到 $f_1$ 的单射性和各 $f_k$ 的半线性，具体说，平移后的 $d_{34}=\bar h x$。

将 $H_k(v_l)=Y\sigma_k(gS)(h_l-h_k)$ 代入工具篇式 (5)，取 $l=1$。对每个 $h_k\ne h$ 的 $k$，得到
```math
                       \sigma_k(gS) B_1=gS B_k .
```
比较常数及一次项得 $\sigma_k$ 同时固定 $T/(gS)$ 与 $T'/S$。因此 $\operatorname{Gal}(K/\mathbb Q(\omega))$ 是 $h$ 的稳定子群和这两个比值的共同稳定子群的并。两个真子群不能并成全群，故或 $h\in\mathbb Q(\omega)$，或两个比值都属于 $\mathbb Q(\omega)$。

若 $h\in\mathbb Q(\omega)$，由 $h\in\mathbb Q(\zeta_{2e}),\ 3\nmid2e$ 得 $h\in\mathbb Q$。这时 $(U+V)/(1+W)$ 是非零有理数。用[初步分型第 4 节](finite-classes.md)中至多四个单位根的有理线性无关性，合并相同或相反的单位根后，比值只能是 $\pm1$。因 $S\ne0$，比值为 1，即 $h=0$。若此时 $T\ne0$，没有做过原型平移，以 $x$ 为尺度和朝向单位，前三项平移为零、后四项为单位根，违反周长引理。

若 $h\notin\mathbb Q$，两个比值皆在 $\mathbb Q(\omega)$。若 $T\ne0$，则 $g\in\mathbb Q(\zeta_{6e})$，与 $g^\ell=p\notin\mu_6$ 矛盾。因此两种情形都只剩下 $T=0$，即前三项绕母图中心构成实际的三重旋转轨道。注意此前改变原型所做的平移未必为零。

## 3. 四个剩余运动的规范形式

若 $h=0$，则 $U+V=1+W\ne0$，从而 $\{U,V\}=\{1,W\}$。若 $U=1,V=W$，实际朝向已是一个等边三元组和两对相反数。故只剩 $V=1,W=U,\ U\ne1$。

若 $h\notin\mathbb Q$，由 $T'/S\in\mathbb Q(\omega)$ 且 $r^2\ne1$，解出 $(1+U)/(V+W)\in\mathbb Q(\omega)$。其中 $1+U\ne0,\ V+W\ne0$，后一式因 $V^\ell\ne(-W)^\ell$ 成立。由分圆域的交和上述线性无关性，同样得到 $1+U=V+W$。此时 $V=U,\ W=1,\ U\ne1$，因为另一种配对已给 $h=0$。于是
```math
                     h=\frac{U-1}{1+U},\qquad \bar h=-h ,
```
且由 $W^\ell=(-1)^{\ell+1}$ 得 $\ell$ 为奇数。

在两种情形下令 $\epsilon=-U$，则 $\epsilon^\ell=-1$。写 $\operatorname{ord}(\epsilon)=2b$，有 $3\nmid b,\ b>1$。将原型乘以 $g$，再以 $gx(1+\bar h)$ 为平面尺度和朝向单位。把一个运动表示为有序对（朝向，平移），则末四项可排列成
```math
                      (1,1),\quad(\kappa,-1),\quad
                      (\epsilon,\theta),\quad(\epsilon\kappa,-\theta).
                                                                    \tag{3}
```
具体取值如下。

| 情形 | 下标顺序 | $\kappa$ | $\theta$ | $b$ |
|---|---|---|---|---|
| $h=0$ | $3,5,4,6$ | $r$ | $-\epsilon$ | $2$ 或 $\ge4$ |
| $h\notin\mathbb Q$ | $3,6,4,5$ | $-r$ | $\epsilon^2$ | 奇数且 $\ge5$ |

表中平移可直接由 $d_{34}=\bar h x$ 和末四项的差求出。第二行还用了 $(1+h)/(1-h)=U$。前三项仍是一份及其绕母图中心的两个旋转像。平移、旋转原型只是给 $M$ 的列乘单项式或重排，故工具篇引理 1 仍可应用。


## 4. 五阶展开

在当前坐标下，令 $X^t=\exp(zt+y\bar t)$，取工具篇中的解析列 $U(z,y)=M^{-1}e_+$。这一节 $U$ 只表示该列。前三项的作用在所有不被 3 整除的输出频率上为零。事实上，对任意列，前三项输出的行下标乘 $\omega$ 时，只是把这三项循环置换。

用中国剩余定理取
```math
             n\equiv 2\bmod 3,\qquad n\equiv b\bmod 2b,
              \qquad j=n-5 .
```
这样 $\epsilon^n=-1,\ 3\mid j,\ \widehat U_0(j)\ne0$。定义
```math
              v_t=\frac{[z^t]\widehat U(j+t;z,0)}
                                {\widehat U_0(j)} .
```
于是 $v_0=1$。对 $3\nmid j+t$，根据 (3) 将 $MU=e_+$ 在频率 $j+t$ 取 $z^t$ 系数，得到
```math
 0=\sum_{a=0}^t
 \frac{\big(1+(-1)^a\kappa^{j+t-a}\big)
       \big(1+\theta^a\epsilon^{j+t-a}\big)}{a!}\,v_{t-a}.       \tag{4}
```
确切地，运动 $(u,t_0)$ 贡献的乘子是 $u^{j+t-a}t_0^a/a!$。下文仅用 $t=1,2,4,5$，无须知道 $v_3$。

### 4.1 第一行且 $b\ge4$

有 $\kappa=r,\ \theta=-\epsilon$，故 (4) 的第二因子为 $1+(-1)^a\epsilon^{j+t}$。在 $t=1,2,4$，$1+\epsilon^{j+t}\ne0$。依次算得
```math
                      v_1=0,\qquad v_2=r^2,\qquad v_4=-5r/12 .
```
特别地，在 $t=4$ 时 $v_3$ 的系数含 $1-r^{j+3}=0$。在 $t=5$ 时偶数 $a$ 的项全消失，留下
```math
       0=2\big((1-r)v_4+(1-r^2)v_2/6\big)
                        =-7(r-r^2)/6 ,
```
矛盾。

### 4.2 第一行且 $b=2$

此时 $\epsilon^2=-1,\ \epsilon^{j+1}=-1$，故 $t=1$ 不再确定 $v_1$。改在频率 $j+1$ 取 $z^2 y$ 系数。运动 $(u,t_0)$ 提供 $z^a y^c$ 时，乘子为
```math
                   u^{j+1-a+c}\frac{t_0^a\bar t_0^c}{a!c!}.
```
式 (3) 四项相加后，第二因子 $1+(-1)^{a+c}\epsilon^{j+1}$ 消去总次数为偶数的项。对于 $(a,c)=(1,0),(2,1)$，第一因子均为 $1-r^j=0$。只剩 $(0,1)$ 项，给出 $2(1-r^2)v_2=0$。于是 $v_2=0$。再看 (4) 的 $t=5$，便有 $v_4=0$。

现在 $t=2,4$ 分别给出
```math
           (1-r)(1+\epsilon)v_1+(1-\epsilon)=0,\qquad
           (1-r)(1-\epsilon)v_1/6+(1+\epsilon)/12=0 .
```
用前式代入后式，左边成为 $(1+\epsilon)/4\ne0$，矛盾。

### 4.3 第二行

此时 $n$ 为奇数，$j$ 为偶数，$\kappa=-r,\ \theta=\epsilon^2$。由 (4) 的 $t=1,2,4$，得
```math
 \begin{aligned}
 v_1&=0,\\
 v_2&=-\frac{1-\epsilon^{-1}}{(1+r^2)(1-\epsilon^{-3})},\\
 v_4&=-\frac{(1+r^2)(1-\epsilon)v_2/2+(1-\epsilon^3)/12}
                        {(1+r)(1-\epsilon^{-1})}.
 \end{aligned}
```
这里 $v_3$ 的系数在 $t=4$ 有因子 $1+\epsilon^n=0$，在 $t=5$ 有因子 $1+\kappa^{j+3}=0$。于是 $t=5$ 给出
```math
\begin{aligned}
0&=(1-r)(1-\epsilon)v_4+(1-r^2)(1-\epsilon^3)v_2/6\\
 &=\frac{(r-r^2)\epsilon(\epsilon-1)
             (\epsilon^4+4\epsilon^3-\epsilon^2+4\epsilon+1)}
             {12(\epsilon^2+\epsilon+1)} .
\end{aligned}
```
因此 $z_0=\epsilon+\epsilon^{-1}$ 满足 $z_0^2+4z_0-3=0$。此多项式在有理数域不可约，有一根为 $-2-\sqrt7<-2$。单位根与其逆之和的所有共轭都在 $[-2,2]$，矛盾。

至此两类大小 3 和 4 的情形全部排除。由初步分型定理 3，任一奇异频率 $\ell$ 都使 $u_i^\ell\in\mu_6$。其中有三元组和相反对，故像群恰为 $\mu_6$。因此 $(m,\ell)=m/6=e$，模 $m$ 仅有 $\ell=\pm e$；二者互为共轭，且 $3\nmid e$。定理得证。
