# 八阶的两型都不成立

> 研究稿，未经同行评审 · [结果导读](../../../RESULTS.md) · [复核范围](../../../VERIFICATION.md) · [在先工作](../../../PRIOR-ART.md)

设 $G=\mu_8\sqcup\mu_8 S,\ Sx=\bar x$，旋转生成元为 $\rho$。[模商群检验](final.md)中剩余的两型都是
```math
\begin{array}{c|c|c}
&\text{保向下标 }T&\text{反向下标 }U\\\hline
0&(0,0,1,1)&(0,2,3)\\
1&(0,1,1,4)&(0,3,6)
\end{array}
```
即除了 $P,SP$，再有三次保向、两次反向放置。两型都满足 $D_0=-7^5$。沿用[偶数阶篇](even.md)的端点方程及记号。下文不对实际平移量的坐标域作任何假定。

## 1. 只用平移生成的格

写七个运动为 $x\mapsto g_i x+t_i$。在余下五次放置中指定第一次 $g_j=\rho$。把坐标原点沿实轴平移
```math
       b=\operatorname{Re}\frac{t_j}{1-\rho},\qquad
       t'_i=t_i+(g_i-1)b .
```
前两次放置的平移仍为零，且 $t'_j=\rho\overline{t'_j}$，因为 $t'_j/(1-\rho)$ 的实部为零。用 $t'_i$ 代替 $t_i$ 所得矩阵记为 $M'$。先把平移、所有相关顶点、$b$ 及它们的 $G$ 像都放在有限秩格 $\Lambda$ 内，记 $R_\Lambda=\mathbb Z[\Lambda]$。有
```math
  M'=\operatorname{diag}(X^{-g b})\,M\,\operatorname{diag}(X^{g b}),
  \qquad U'_h=(M')^{-1}e_h
       =X^{h b}\operatorname{diag}(X^{-g b})U_h.
```
第二式用到了 $Sb=b$。因此换原点不会改变这些列分母的不可约因子。

令 $L\subset\Lambda$ 为全部 $g t'_i,\ g\in G$ 生成的加法格。$M'$ 和 $U'_h$ 都可在 $R_L=\mathbb Z[L]$ 及其分式域中计算。取 $E_h\in R_L$ 是 $U'_h$ 的各分量在这个环里的既约分母的最小公倍式。要证明
```math
 \begin{split}
 &v_7(E_h(1))=1,\qquad L\ne0,\\
 &\text{对某个 }l\in L\setminus\{0\}\text{ 及 }a\ge1,\qquad
                   \Phi_{7^a}(X^l)\mid E_h\quad\text{在 }R_L\text{ 上}.
                                                               \tag{1}
 \end{split}
```

首先 $E_h\mid\det M'$，所以 $E_h(1)\ne0$。在 $R_\Lambda$ 中的公分母也一定被 $E_h$ 整除。确实，将一个这样的公分母按 $\Lambda/L$ 的陪集拆成 $\sum X^\gamma Q_\gamma,\ Q_\gamma\in R_L$。乘以 $U'_h$ 后各陪集分量仍须落在 $R_L$ 中，故 $E_h\mid Q_\gamma$ 对每个分量都成立。这里可先乘去 $U'_h$ 在 $R_L$ 上的一个公分母，再逐陪集比较。

由偶数阶篇第 3 节，$R_\Lambda$ 中的既约公分母在 1 处的七进赋值至多是 1。若至少为 2，则两个不同的七次幂阶分圆因子各带来四个不同的旋转像。它们在同一方向上时阶数不同，在两条不同母图边方向上时所属的旋转轨道不同，故 $7^8\mid D_0$，矛盾。另一方面 $M_0=M'(1)$ 的列和都是 7，故 $U'_h(1)=M_0^{-1}e_h$ 各分量之和是 $2/7$，必有 $7\mid E_h(1)$。这给出第一步的赋值结论。

于是 $E_h$ 在 $R_\Lambda$ 中一定含有 $\Phi_{7^c}(X^\lambda)$，其中 $c\ge1,\ \lambda$ 在 $\Lambda$ 中本原。把 $\lambda$ 扩成格基，代入 $X^\lambda=\xi$，其中 $\xi$ 是本原 $7^c$ 次根，其他基元保留为独立变量。因为 $E_h$ 恒消失，必有 $L\cap\mathbb Z\lambda\ne0$，否则 $E_h$ 的各单项式不会合并。写 $L\cap\mathbb Z\lambda=\mathbb Z l,\ l=r\lambda,\ r>0$。按 $\mathbb Z l$ 的陪集拆开 $E_h$，每一组作为 $X^l$ 的 Laurent 多项式，都在 $\xi^r$ 处消失。此根若为 1，则 $E_h(1)=0$，不可能。设其阶为 $7^a$，即可在每一组提出因子 $\Phi_{7^a}(X^l)$。这证明 (1)。

使用较小的格 $L$ 是为了保证后面的模 7 投影在某个平移上非零。若只在包含所有顶点的格上取投影，平移可能全被 7 整除。

## 2. 截断到五次项

在七进整系数环 $\mathbb Z_{(7)}[L]$ 内，定义
```math
     W_h(X)=\frac{7}{E_h(1)}E_h(X)U'_h(X),\qquad W_h(1)=7M_0^{-1}e_h .
```
对任一可加映射 $\psi:L\to\mathbb F_7$，在模 7 后作环同态
```math
          X^x\longmapsto
          \sum_{j=0}^5\frac{z^j\psi(x)^j}{j!}
                           \ \in\ \mathbb F_7[z]/(z^6).
```
这是环同态，因到五次项的指数公式只用可逆阶乘。记 $M'$ 的像为 $M(z)$。特征 7 中 $\Phi_{7^a}(Y)=(Y-1)^{6\cdot7^{a-1}}$，所以 (1) 迫使 $E_h$ 的像为零。因此

> 对每个这样的投影，八个列向量 $7M_0^{-1}e_h\bmod7$ 都必须能作为 $w(0)$，满足 $M(z)w(z)=0\bmod z^6$。

以下具体选择一个投影。$L/7L$ 非零，$\rho$ 在其上满足 $\rho^4+1=0$。在 $\mathbb F_{49}=\mathbb F_7[\mathrm i],\ \mathrm i^2=-1$ 中，
$Y^4+1$ 的根是
```math
                        d(1\pm\mathrm i),\qquad d=2,-2 .
```
每一对互为逆元并互为 Frobenius 共轭，对应一个在 $\mathbb F_7$ 上不可约的二次因子。由两个因子互素，把 $L/7L$ 分解为相应的两个分量。各分量均在 $S$ 下稳定，因 $S\rho S=\rho^{-1}$。选任一非零分量，令 $\rho$ 为其上乘 $d(1+\mathrm i)$，这就使它成为 $\mathbb F_{49}$ 向量空间，$S$ 对域共轭半线性。

在这个分量上存在非零的 $\mathbb F_{49}$ 线性函数 $\ell$，满足 $\ell(Sx)=\overline{\ell(x)}$。事实上取任何非零线性函数 $u$，用 $u+\overline{u\circ S}$ 即可，若为零则把 $u$ 换为 $\mathrm i u$ 再取和。延拓为在另一个分量上取零，取 $\psi=\operatorname{Re}\ell$，这里实部指取基 $1,\mathrm i$ 中的第一坐标。

五个未固定放置按上表先保向后反向的顺序，分别记其 $\ell(t'_i)=v_i+\mathrm i w_i$。未知向量为
```math
           V=(v_1,\ldots,v_5,w_1,\ldots,w_5)\in\mathbb F_7^{10}.
```
它一定非零。否则由 $\ell$ 与旋转和反射相容可知 $\ell$ 在 $L$ 的全部生成元上为零。还须满足
```math
                         (1-d)v_j-dw_j=0                     \tag{2}
```
即 $t'_j=\rho\overline{t'_j}$ 投影后的实部条件。

## 3. 有限线性检验

[eight.py](eight.py) 用整数和模 7 消元构造输入，[eight.cpp](eight.cpp) 检查五次项可解性。这里给出具体矩阵步骤，便于独立复算。

群的顺序为 $1,\rho,\ldots,\rho^7,S,\rho S,\ldots,\rho^7 S$。令
$M(z)=M_0+\sum_{j=1}^5M_j z^j$。其中 $M_j$ 在每行 $g$ 有五个未合并的贡献，来自第 $i$ 个未固定的放置时，列为 $gg_i$，值为
$\psi(g t'_i)^j/j!$。若 $\rho^k$ 的像是 $x+\mathrm i y$，则 $\psi(\rho^k t'_i)=xv_i-yw_i$，$\psi(\rho^k S t'_i)=xv_i+yw_i$。

1. 两型在 $\mathbb F_7$ 上都有 $\operatorname{rank} M_0=11$。取右核基为矩阵 $K$ 的五列，左核基为矩阵 $L_0$ 的五行，另求 $M_0 R M_0=M_0$ 的一个解 $R$。对八个向量 $7M_0^{-1}e_h$，程序先在整数上乘回 $M_0$ 核对，再模 7，所得向量张成三维空间。让 $K$ 的前三列为它们的一组基。
2. 若 $w(0)$ 是这前三列中的任意一列，一次项要求 $L_0 M_1 w(0)=0$。这些关于 $V$ 的线性齐次条件连同 (2) 给出一个维数 $b=7$ 或 8 的空间。将 $V$ 同乘非零标量等价于对 $z$ 作同样缩放，所以只需试 $(7^b-1)/6$ 个非零射影代表。程序按基系数的最后一个非零值为 1 来枚举。
3. 对每个 $V$，置 $Y_0=K$，依次计算
```math
    Z_t=\sum_{j=1}^t M_jY_{t-j},\qquad
    J_t=L_0 Z_t,\qquad Y_t=-R Z_t\qquad(1\le t\le5).
```
必要且充分的检验是，给定 $c_0$ 分别为五维空间前三个坐标向量时，以下 25 个标量方程对 20 个未知量 $c_1,\ldots,c_4$ 各自有解。
```math
                  \sum_{u=0}^{t-1} J_{t-u}c_u=0,
                             \qquad 1\le t\le5 .              \tag{3}
```
确实，设此前各阶写作 $w_r=\sum_{u=0}^rY_{r-u}c_u$。则 $M_0 w_t$ 须等于 $-\sum_{u<t}Z_{t-u}c_u$，由左核检验恰得 (3)。可解时其通解为 $R$ 乘右侧再加 $Kc_t$，与上述写法一致。最后的 $c_5$ 不影响检验。
4. 把三种右侧并列作模 7 消元。下表末列统计三种右侧都可解的 $V$ 的代表数。

| 型 | $d$ | $b$ | 所检代表数 | 通过数 |
|---:|---:|---:|---:|---:|
|0|2|7|137257|0|
|0|−2|8|960800|0|
|1|2|8|960800|0|
|1|−2|7|137257|0|

计算只需整数。例如 $Z_t$ 的每项在取模前至多 $5\cdot5\cdot 6^2=900$，左乘 $L_0$ 或 $R$ 得到的每个整数至多 $16\cdot6\cdot900$，均可用 32 位有符号整数。程序入口、断言和复算方式见[上一节的说明](final.md)。

由 (1) 和第 2 节，若存在分割，表中至少一行应有通过者，矛盾。因此 $D_0\ne0$ 的全部情形排除。
