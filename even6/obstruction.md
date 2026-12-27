# 对全等分割中刚体运动的算术限制

> 研究稿，未经同行评审 · [结果导读](../RESULTS.md) · [复核范围](../VERIFICATION.md) · [在先工作](../PRIOR-ART.md)

以下结论给出整份刚体运动的必要条件。它们能一次排除无限多组候选动作。它们没有排除某个 $(n,k)$ 的所有其他动作，因此不应计作无条件的否定解。

全文把平面视作复平面。取 $n\ge 3$，$\zeta=\exp(2\pi i/n)$，$D>0$，正 $n$ 边形 $P$ 的顶点是 $D\zeta^j$。每份允许为有限个闭多边形的并，内部两两不交。设第 $i$ 份由同一个原型经
```math
g_i(x)=U_i x+t_i
```
得到，其中 $U_i$ 是实正交线性变换，可以反向。

## 1. 任意运动组的端点计数

选定任意参照点 $c$。令 $G$ 是包含所有 $U_i$、母图线性对称群和 $-I$ 的正交群子群。选一个 $G$ 不变的加法子群 $\Lambda\subset\mathbb C$，使
```math
U_i c+t_i-c\in\Lambda\qquad(1\le i\le k).
```
总可以取这些向量的 $G$ 轨道生成的加法群。以下讨论不要求 $\Lambda$ 离散。

记 $[x]$ 为 $x$ 对关系 $x\sim y\iff x-y\in\Lambda$ 或 $x+y\in\Lambda$ 的等价类。反射 $J(x)=\zeta\bar x$ 在等价类上也良定，仍记为 $J$。令
```math
N_c(b)=\#\{0\le j<n:[D-\zeta^{-j}c]=b\}.
```

**定理 1**　若 $c=0$ 或 $\bar c/c\in\langle\zeta\rangle$，则对任意等价类 $b$，都有
```math
k\mid 2\bigl(N_c(b)-N_c(Jb)\bigr). \tag{1}
```
特别地，若 $k\nmid 2n$，取 $c=0$，则
```math
(1-\zeta)D\in\Lambda\quad \text{或}\quad(1+\zeta)D\in\Lambda. \tag{2}
```

**证明**　设 $F$ 是等价类上任意满足 $F(Jb)=-F(b)$ 的整数值函数。对任一条无向法线方向 $\ell$ 及一点 $x$ 定义权 $w(\ell,x)$。取第零条边 $[D,D\zeta]$ 的无向法线方向为 $\ell_0$。若 $\ell=V\ell_0$ 且 $V\in G$，令
```math
w(\ell,x)=\det(V)F([V^{-1}(x-c)]).
```
否则取零。$\ell_0$ 的正交稳定子仅有 $I,-I,J,-J$。取模时已经识别相反数，且 $F$ 对 $J$ 反号，因此定义与 $V$ 的选取无关。由平移条件，
```math
w(U_i\ell,g_i x)=\det(U_i)w(\ell,x).
```

给每段边界定向，使所在区域在左侧。对每段从 $x$ 到 $y$、法线方向为 $\ell$ 的边，计入 $w(\ell,x)-w(\ell,y)$，再对所有边求和。此和有两条性质。

1. 将边细分不改变和。将各多边形的边按所有交点、重叠端点细分后，内部边两侧取向相反，贡献抵消。故此和对有限多边形分割可加。若区域有洞，洞的边界同样按区域在左来定向。
2. 整份经 $g_i$ 移动后和不变。反射会同时使权反号并交换边界线段的起终点。

所以母图的和为 $k$ 的倍数。依次用 $V(x)=\zeta^j x$ 表示母图各边方向，起点和终点给出的类分别是 $[D-\zeta^{-j}c]$、$[D\zeta-\zeta^{-j}c]$。这里需要注意，后者的多重集一般未必是前者经 $J$ 得到的多重集，除非 $\bar c/c$ 是 $n$ 次单位根或有其他对称条件。对任意 $c$，令
```math
M_c(b)=\#\{0\le j<n:[D\zeta-\zeta^{-j}c]=b\}.
```
取 $F=1_b-1_{Jb}$，得到始终成立的公式
```math
k\mid N_c(b)-N_c(Jb)-M_c(b)+M_c(Jb). \tag{3}
```
当 $c=0$ 或 $\bar c/c\in\langle\zeta\rangle$ 时，$M_c(b)=N_c(Jb)$，即得 (1)。此时若 $c=0$ 且 (2) 不成立，取 $b=[D]$ 会给出 $k\mid2n$，矛盾。证毕。

这一端点计数与平移剪拼问题中用旗标构造可加量的思路相关，可参见 [Lev 与 Liu 关于格平移剪拼的论文](https://arxiv.org/abs/1804.09920)。上述论证直接处理所有给定旋转、反射及平移，并未调用格平移分类定理。

## 2. 偶边形的加强条件

下设 $n=2m\ge6$，$\Gamma=\mathbb Z[\zeta]$。记 $D_n$ 为母图的线性对称群。

**引理**　在环 $\Gamma/2\Gamma$ 中，$\zeta$ 的像 $z$ 恰有阶 $m$。集合
```math
X=\{1,z,\ldots,z^{m-1}\}
```
没有非零加法平移周期。

**证明**　写 $n=2^a u$，$u$ 奇，$e=2^{a-1}$，故 $m=eu$。由分圆多项式的标准性质，
```math
\Gamma/2\Gamma\simeq\mathbb F_2[T]/(\overline{\Phi}_u(T)^e),
```
其中 $z$ 对应 $T$。这里用了 $\Phi_n$ 在有理数域上不可约及分圆多项式的素数幂公式，详见 [Keith Conrad 的 Cyclotomic Extensions 第 5 节](https://kconrad.math.uconn.edu/blurbs/galoistheory/cyclotomic.pdf#page=9)。具体地，$\Phi_{2^a u}(T)=\Phi_u(T^{2^a})/\Phi_u(T^{2^{a-1}})$，再在特征二中化简。由于 $u$ 是奇数，$\overline{\Phi}_u$ 的根互异且都是本原 $u$ 次单位根。

对 $1\le j<m$，多项式 $1-T^j$ 在这些根上重数都相同。若 $u\nmid j$，重数为零。若 $u\mid j$，重数为 $2^{v_2(j)}$，至多 $e/2$。这是因为 $1-T^j$ 是 $1-T^{j/2^{v_2(j)}}$ 的 $2^{v_2(j)}$ 次幂。因此 $z^j\ne1$，而 $z^m=1$。同理对 $1\le j,l<m$，
```math
(1-z^j)(1-z^l)=0\quad\Longrightarrow\quad j=l=m/2.
```
事实上只有两个重数都等于 $e/2$ 才可能，迫使两个指数都是 $m/2$。

若 $h\ne0$ 且 $X+h=X$，则 $h=1-z^j$。每个 $z^r h$ 也是非零平移周期，均在至多有 $m-1$ 个元素的集合 $(X-1)\setminus\{0\}$ 中。故 $z^l h=h$ 对某个 $1\le l<m$ 成立。上式迫使 $j=m/2$。于是非零周期至多只有一个，特别有 $zh=h$。再用上式得到 $1=m/2$，这与 $m\ge3$ 矛盾。证毕。

**定理 2**　设 $k\nmid4$，$U_i\in D_n$。若存在 $A\ne0$，满足 $\bar A/A\in\langle\zeta\rangle$ 且
```math
U_i A+t_i-A\in2A\Gamma\qquad (1\le i\le k),
```
则
```math
(1-\zeta)D/A\in2\Gamma\quad\text{或}\quad(1+\zeta)D/A\in2\Gamma. \tag{4}
```

**证明**　取 $G=D_n$，$c=A$，$\Lambda=2A\Gamma$。将复坐标除以 $A$，记 $B=D/A$。暂在加法群 $C=\mathbb C/2\Gamma$ 中计算，再把相反数识别为同一类。起点与终点类分别来自
```math
B-X,\qquad \zeta B-X,
```
其中 $X$ 视为 $C$ 中的子集，每个元素初始重数均为二。

若识别相反数后起点类全都由两个不同元素合并而成，则 $2B-X=X$ 且 $2B\ne0$ 在 $C$ 中成立。由于 $-X=X$，这与引理矛盾。因此至少有一个起点类的重数仍为二。由 (1) 和 $k\nmid4$，该类也必须是终点类。从而至少存在一个符号 $\epsilon\in\{1,-1\}$ 和两个整数 $i,j$ 使
```math
(1-\epsilon\zeta)B\equiv\zeta^i-\epsilon\zeta^j\pmod{2\Gamma}. \tag{5}
```

下面说明只可能出现 $B\in\Gamma$ 或 $2B\notin\Gamma$ 这两种情况。

- 若 $u>1$，则 $1-\epsilon\zeta$ 在 $\Gamma/2\Gamma$ 中可逆，因为 $1$ 不是 $\overline{\Phi}_u$ 的根。因此若 $2B\in\Gamma$，将 (5) 乘以二即得 $2B\in2\Gamma$。
- 若 $u=1$，则 $\Phi_n(T)=T^m+1$，其中 $m$ 偶。把 $T=\epsilon$ 代入可知 $2\in (1-\epsilon\zeta)\Gamma$。在 $\Gamma/(1-\epsilon\zeta)\Gamma$ 中有 $2=0$ 且 $\zeta=\epsilon=1$，故 (5) 右边及模数都能被 $1-\epsilon\zeta$ 整除，得 $B\in\Gamma$。

若 $B\in\Gamma$，取相反数对 $B-X$ 和 $\zeta B-X$ 里的每个元素都没有影响。若 $2B\notin\Gamma$，则取相反数不会合并 $B-X$ 之内的两个元素，$\zeta B-X$ 同理，且起终点间每次匹配都用同一个符号，否则把两个符号对应的 (5) 相加会得 $2B\in\Gamma$。故两边每个类的重数皆为二，由 (1) 和 $k\nmid4$，两边类的集合完全相同。有一个固定符号 $\epsilon$ 使得 $B-X=\epsilon\zeta B-X$ 在 $C$ 中成立。引理表明 $(1-\epsilon\zeta)B=0$ 在 $C$ 中成立，得到 (4)。证毕。

## 3. 偏心旋转六等分

令 $n=2m\ge6$，$3\nmid n$。取穿过原点和非零点 $A$ 的母图对称轴，写关于此轴的反射为 $S$。设 $R=\zeta^r\ne1$，$T=(1-R)A$。考虑六个作用于同一原型的运动
```math
x,\quad -x,\quad Sx,\quad -Sx,\quad Rx+T,\quad -Rx-T. \tag{6}
```
以 $A$ 为原点时，六个平移部分均为 $0$ 或 $-2A$，故定理 2 适用。

若 $R$ 的阶含有奇素因子，则对某个符号有
```math
(1\pm\zeta)D/T\in2\Gamma. \tag{7}
```
确实，$\bar T/T\in\langle\zeta\rangle$，故 $T\Gamma$ 对 $D_n$ 不变。由 (2)，对某个符号 $\sigma$ 有 $L=(1-\sigma\zeta)D/T\in\Gamma$。另由 (4)，对某个符号 $\epsilon$ 有 $(1-\epsilon\zeta)(1-R)D/T\in2\Gamma$。两边乘 $1-\sigma\zeta$，可知 $(1-\epsilon\zeta)(1-R)L\in2\Gamma$。由于 $u>1$ 且 $u\nmid r$，前两个因子在模二环中都可逆，故 $L\in2\Gamma$。

特别地，若 $T=1$ 且 $D$ 为实数，(7) 迫使 $D\in2\Gamma$。令 $w=(1-\sigma\zeta)D/2\in\Gamma$。利用实性，有 $w=-\sigma\zeta\bar w$。模掉 $(1-\sigma\zeta)\Gamma$ 后，共轭变为恒等，故 $2w=0$。又因 $1-\sigma\zeta$ 模二可逆，此商环中 $2$ 可逆，从而 $w\in(1-\sigma\zeta)\Gamma$，得到所求结论。

**例子**　考虑正十四边形，取 $R=\zeta^2$，$T=1$，$A=1/(1-R)$，$Sx=\zeta^5\bar x$。这确是穿过 $A$ 的对称轴，因为 $A/\bar A=-R^{-1}=\zeta^5$。若外接圆半径 $D$ 为奇整数，则 (6) 这六个运动不可能给出全等分割，不论原型使用多少个多边形、采用什么切线方向。原因是 $D\notin2\Gamma$。此例仍允许其他运动组有解。

## 4. 搜索网格本身的限制

额外假设所有分割顶点都属于
```math
\mathcal R=\mathbb Z[1/(2n),\exp(\pi i/n)].
```
对任何素数 $p\nmid 2n$，若 $p^a\mid k$，则
```math
D\in p^{\lceil a/2\rceil}\mathcal R.
```
这里“分割顶点”包括母图顶点和原型各多边形的顶点。若已给出母图内的成品，只需其中某一整份可以用顶点在此环中的多边形作内部不重叠的细分。

**证明**　对逆时针多边形的边 $[x,y]$ 求和，鞋带公式给出 $4i$ 倍面积为 $\sum(\bar x y-x\bar y)$，属于 $\mathcal R$。因此
```math
4i\operatorname{area}(P)=nD^2(\zeta-\zeta^{-1})\in p^a\mathcal R.
```
模 $p$ 的分圆多项式 $\overline\Phi_{2n}$ 无重根，因为它整除 $T^{2n}-1$ 且 $p\nmid2n$。其根均为本原 $2n$ 次单位根，因此 $\zeta-\zeta^{-1}$ 模 $p$ 可逆。该因子也模 $p^a$ 可逆，可由几何级数求逆。于是 $D^2\in p^a\mathcal R$。商环 $\mathcal R/p\mathcal R$ 无非零幂零元，所以若 $a\ge1$ 则 $D\in p\mathcal R$。除去 $p^2$ 继续归纳，即得所需结论。

若法线均为 $\exp(\pi i j/n)$，直线方程为 $2\langle z,\exp(\pi i j/n)\rangle=b$ 且 $b\in\mathcal R$ 为实数，则非平行直线的交点自动落入 $\mathcal R$。事实上换成关于 $z,\bar z$ 的复线性方程组，行列式是单位根乘以某个 $1-\zeta^l$，$n\nmid l$。后者是 $\mathcal R$ 中的单位，因为所有 $1-\zeta^l$，$1\le l<n$ 的乘积是 $n$。故上述条件适用于这整个网格系列。

例如对于第三节的十四边形模型，若 $T=1$ 且坚持在此网格上搜索，那么除了运动给出的 $D\in2\Gamma$ 外，面积还要求 $D\in3\mathcal R$。两者合起来给出 $D\in6\mathcal R$。后一条整除性依赖网格假设，不能用来排除任意方向、任意坐标的分割。
