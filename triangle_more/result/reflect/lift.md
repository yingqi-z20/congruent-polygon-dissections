# 在位移投影后补回四个频率的约束

> 研究稿，未经同行评审 · [结果导读](../../../RESULTS.md) · [复核范围](../../../VERIFICATION.md) · [在先工作](../../../PRIOR-ART.md)

本篇继续[位移秩定理](narrow.md)。取
```math
   t_i=c+p_i b+u_i,\quad D_i=x_i u_i,\quad x_i=r_i^{-1},
   \quad c,u\in\mathbb R,\quad u_i\in Ku,\quad
   \pi:\mathbb C\to\mathbb C/Ku .
```
记 $k=\mathbb Q(\mu_f)$，$K=\mathbb Q(\mu_m)$。把原型改为 $Q=P+b$，于是两份反射伙伴为 $Q-b,\bar Q-\bar b$，其余五份为 $c+p_i Q+u_i$。

固定任意一个无向直线方向，记 $F_g,G_g$ 为 $gQ,g\bar Q$ 在此方向上的端点量，$g\in H=\mu_m$。只使用余下五份之并关于实轴对称这一事实。对 $g_0\in H$，写
```math
   Y_j=\sum_{y\in\mu_f} y^j F_{g_0\rho y},\qquad
   Z_j=\sum_{y\in\mu_f} y^j G_{g_0\bar\rho y}.
```

**定理。** 对模 $f$ 的四个非零的 $L=f/5$ 的倍数 $j$，各有一个不为零的 $A_j\in k$，使
```math
                          A_j\pi Y_j=\bar A_j\pi Z_j .            \tag{1}
```
系数与 $g_0$ 及选用的无向方向无关。这里特意要求 $f>5$。

若直接把 $Ku$ 中的所有指数投影为零，所得的对称方程在这四个频率上都是 $0=0$。我们先取二阶混合导数，然后再读出投影后的限制。

## 1. 一个五点代数引理

令 $\ell(t)$ 是循环群 $\mathbb Z/f$ 中阶整除 5 的下标，以下用两种方式编号 $t\in\mathbb F_5$。相应地设 $c_i=x_i^{\ell(1)}$，仍是五个互异的五次根。若与前篇的 $x_i^L$ 不同，只是把频率换成另一套编号。令
```math
                 E_t(v)=\sum_{i=0}^4 c_i^t v_i .
```

* 若 $5\nmid L$，令 $\ell(t)\equiv0\bmod L,\ \ell(t)\equiv t\bmod5$。取 $a\in I=\mathbb F_5^\times$，设 $k_a\equiv1\bmod L,\ k_a\equiv a\bmod5$。则 $x_i=c_i b_i,\ b_i\in\mu_L$。
* 若 $5\mid L$，令 $\ell(t)=tL$，取 $a\in I=\mathbb F_5$ 和 $k_a=1+aL$。

两种情形下 $k_a$ 均与 $f$ 互素，且 $k_a-k_b=\ell(a-b)\bmod f$。写 $\tau_a$ 为 $k$ 上将 $f$ 次根取 $k_a$ 次幂的自同构。在第一种情形它们是乘法群，在第二种情形它们是加法群。

**代数引理。** 给定 $q=(q_i)\in k^5$，假设 $q\notin\operatorname{span}_k\{\mathbf1,x\}$。写
```math
 \begin{aligned}
     q^a&=\tau_a(q),\qquad x^a=\tau_a(x),\\
     l_{a,t}&=E_t(q^a)/E_t(x^a),\qquad
     v_{a,t}=q^a-l_{a,t}x^a \qquad(t\in\mathbb F_5^\times).
 \end{aligned}
```
分母不为零，因为 $\ell(t)+k_a$ 不被 $L$ 整除，五个 $x_i$ 取该次幂后不可能构成正五边形。则至少有一组 $t,a,b$ 使
```math
           t+a-b\ne0,\qquad
           B_t(v_{a,t},\overline{v_{b,-t}})\ne0,\qquad
                  B_t(v,w)=\sum_i c_i^t v_i w_i .                \tag{2}
```
所有下标的加减在 $\mathbb F_5$ 中进行。

### 1.1 三维空间中的配对

在四维空间 $V=k^5/k\mathbf1$ 中，用同一个字母表示向量及其类。对每个 $t\ne0$，$E_t=0$ 定义三维子空间 $H_t$。$B_t$ 在 $H_t$ 上定义了非退化双线性型。事实上在原五维空间中 $B_t$ 非退化，$E_t=0$ 是常量列的正交补，限制后的根正是常量列，商去它即可。

定义二维平面和非零向量
```math
              P_a=\langle q^a,x^a\rangle,\qquad
              0\ne v_{a,t}\in P_a\cap H_t .
```
交集恰为一条直线，因为 $E_t(x^a)\ne0$。另有
```math
                              \langle x^a:a\in I\rangle=V.          \tag{3}
```
若 $5\mid L$，五个向量的坐标是 $x_i c_i^a$，在五维空间已构成基。若 $5\nmid L$，四个向量的坐标为 $b_i c_i^a$，在五维空间线性无关，且它们的张成空间不含常量列。否则会有 $\sum_i b_i^{-1}=0$，但 $b_i$ 的阶都整除 $L$，与 2、3、5 均互素，不能有这样的五项消失和。

令 $U_t=\langle v_{a,t}:a\in I\rangle,\ r_t=\dim U_t$。配对矩阵为
```math
           M_t=(B_t(v_{a,t},\overline{v_{b,-t}}))_{a,b\in I}.
```
因 $\overline{U_{-t}}$ 也在 $H_t$ 中，故
```math
               r_t+r_{-t}-3\le \operatorname{rank}M_t
                           \le\min(r_t,r_{-t}).                  \tag{4}
```
以下反设 (2) 失败，即 $M_t$ 的非零元只可能在 $b=a+t$ 的位置。这些位置的行、列分别互异，因此非零元数就是矩阵秩。

还有一个方便的观察。若各个 $P_a$ 含一条共同直线 $\langle v\rangle$，则必有某个 $r_t=3$。因为四个 $E_t,\ t\ne0$ 在 $V$ 上分离向量，取 $E_t(v)\ne0$。沿此直线把 $x^a$ 投影至 $H_t$，结果在 $P_a\cap H_t$ 内，而所有结果由 (3) 张成 $H_t$。


### 1.2 加法情形

若 $5\mid L$，$\tau_s$ 固定 $c_i$，把位置 $(a,b)$ 送到 $(a+s,b+s)$。所以 $M_t$ 若非零，所有五个候选位置都非零，与矩阵秩至多为 3 矛盾。于是所有 $M_t=0$。由 (4)，$r_t+r_{-t}\le3$，故各 $r_t\le2$，至少一个为 1。该一维空间就是全部平面共有的一条直线，与上节末的观察矛盾。

### 1.3 乘法情形

若 $5\nmid L$，$\tau_s$ 同时将 $a,b,t$ 乘以 $s$，所以各 $r_t$ 有共同值 $r$。矩阵 $M_t$ 中行 $a=-t$ 必全零，因为 $0\notin I$。若 $r=3$，由配对非退化，便有 $v_{-t,t}=0$，矛盾。若 $r=1$，全部平面含共同直线，同样矛盾。故只能有 $r=2$，且没有共同直线。由 (4)，$M_t$ 秩为 1 或 2。取复共轭把 $M_t(a,b)$ 送到 $M_{-t}(b,a)$，再用 $\tau_{-1}$ 得 $M_t(-b,-a)$。因此候选行 $a=t,2t,3t$ 中，第一行和第三行要同时非零或同时为零。

若秩为 1，则只有 $a=2t$ 这一行非零。因此 $a\ne2t$ 的三个 $v_{a,t}$ 落在同一条直线 $L_t$ 上，因为配对限制到 $U_t$ 后的左核维数为 1。$L_t$ 在除 $P_{2t}$ 外的三个平面中。四条 $L_t$ 互异，否则有一条直线在全部平面中。但任意两个平面都包含其中两条直线，从而全部平面相等，与 (3) 矛盾。

若秩为 2，则非零行是 $a=t,3t$。另外两个向量 $v_{2t,t},v_{4t,t}$ 在同一条直线 $L_t$ 上，因为 $\overline{U_{-t}}$ 在 $H_t$ 中的正交补维数为 1。于是 $P_a$ 含 $L_{3a},L_{4a}$ 两条直线。这两条不能相同。否则通过 $\tau_s$ 得所有 $L_{3a}=L_{4a}$，且 $3/4=2$ 生成 $\mathbb F_5^\times$，所以四条都相同，矛盾。因此 $P_a$ 恰由这两条直线张成。由 (3)，四条 $L_t$ 张成四维空间，因而线性无关。然而 $U_t$ 除了包含 $L_t$，还包含线性无关的 $v_{t,t},v_{3t,t}$，其线性无关性由配对矩阵中的两个非零行可知。这两个向量分别属于 $P_t,P_{3t}$，都在另外三条直线的张成空间内，与 $r_t=2$ 矛盾。代数引理证毕。

## 2. 应用于端点量

在 $Ku$ 上选一个取值于 $k$ 的 $k$ 线性映射 $P_0$，与复共轭交换，且不消去[位移秩定理](narrow.md)式 (2) 中的某个非零 $\lambda_t$。这样的映射存在。取 $Ku$ 的一个实向量组成的 $k$ 基即可，例如先在 $K^+u$ 中取 $k^+$ 基，其中 $K^+,k^+$ 各表示相应最大实子域。把 $P_0$ 扩张为定义在全部相关点上的有理线性映射。令 $q_i=P_0(D_i)$。

由于前篇的 $E_t(D)/E_t(x)$ 为实数，其中指定的一个为零，另有一个 $P_0$ 下不为零，这些比值在 $q$ 上也为实数且不全相同。可见 $q\notin\operatorname{span}_k\{\mathbf1,x\}$。改变下标约定后，上节的各个 $l_{a,t}$ 也是实数，因为它们是这些实比值的域共轭。注意四个原比值中可以有不止一个为零。

固定 $g_0$，用 $y\in\mu_f$ 编号视角 $g_0y$。余下五份之并的镜像对称给出
```math
  \sum_i X^{g_0 y u_i} F_{g_0\rho y r_i}
      =\sum_i X^{g_0 y\bar u_i} G_{g_0\bar\rho y\bar r_i}.          \tag{5}
```
这里 $c$ 为实数，对应的相同行因子已约去。对任意一组 $a,b$，代换
```math
  X^z\longmapsto X^{\pi z}
      \exp\big(s\,\tau_a P_0(z/g_0)
                       +w\,\overline{\tau_b P_0(z/g_0)}\big).
```
将代换后的 $Y_j,Z_j$ 仍记为 $Y_j,Z_j$，上标 $0,s,w,sw$ 表示取常数和相应导数在零点的值，故 $Y_j^0=\pi Y_j$，$Z_j^0=\pi Z_j$。

取 (5) 的频率 $j$。左侧零阶为
$(\sum_i x_i^j)Y_j^0$。对 $s$ 求导，在 $Y$ 以外产生的项为
```math
                     \left(\sum_i x_i^j q_i^a\right)Y_{j+k_a}^0,
```
对 $w$ 求导相应为
```math
                   \left(\sum_i x_i^j\bar q_i^b\right)Y_{j-k_b}^0.
```
这是因为 $u_i=r_iD_i$，把行中 $yr_i$ 换作新的求和变量后，导数只在该变量上引入 $k_a,-k_b$ 次幂。右侧只须将系数取共轭并把 $Y$ 换成 $Z$，导数下标和频率不改变。


按代数引理选 $t,a,b$，令
```math
             j=\ell(t),\qquad h=j+k_a-k_b=\ell(t+a-b)\ne0.
```
取频率 $j$ 的混合导数。因 $\sum_i x_i^j=0$，左侧只剩
```math
 E_t(q^a)Y_{j+k_a}^{w}+
 E_t(\overline{q^b})Y_{j-k_b}^{s}
                  +E_t(q^a\overline{q^b})Y_h^0 .
```
减去频率 $j+k_a$ 的 $w$ 导数等式乘 $l_{a,t}$，以及频率 $j-k_b$ 的 $s$ 导数等式乘 $l_{b,-t}$。因这两个系数均为实数，左右两侧的所有一阶项同时消去。剩下
```math
             B_t(v_{a,t},\overline{v_{b,-t}})\,Y_h^0
           =\overline{B_t(v_{a,t},\overline{v_{b,-t}})}\,Z_h^0 .
```
展开时多出的常数乘积项为
$l_{a,t}l_{b,-t}\sum_i x_i^h=0$。由 (2) 两个系数非零。最后对这个等式中的代数数系数取 $k/\mathbb Q$ 的全部域自同构。因 $F_g,G_g$ 为整数系数，单项式指数不参与域自同构，所得频率遍历四个非零的 $L$ 倍数。定理得证。
