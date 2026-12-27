# 秩下界的补证

> 研究稿，未经同行评审 · [结果导读](../../RESULTS.md) · [复核范围](../../VERIFICATION.md) · [在先工作](../../PRIOR-ART.md)

本章证明共同归约第九节所需的两个估计。关键是把各组右端同时纳入一次方程，每个右端至多使分式域的估计损失一维。模五时甚至没有这一损失。以下论证只用普通 Krull 高度定理，已在 `Height.rank_bound`、`Height.residue_bound` 和 `Diagram.kernel_bounds` 中形式化。

## 1. 同时处理多个右端

设 $R$ 为 Noether 整环，嵌入域 $K$，$\mathfrak m$ 是 $R$ 的素理想。给定矩阵 $A$ 的 $n$ 个列向量 $A_j\in R^l$，另有 $h$ 个列向量 $e_i\in R^l$。设 $R$ 线性泛函 $\ell$ 满足
```math
 a_j=\ell(A_j)\in\mathfrak m,\qquad \ell(e_i)\notin\mathfrak m .
```
下文要求每个满足下式的素理想 $\mathfrak p\subseteq\mathfrak m$ 都有高度至少 $d$。
```math
 \forall i,\ \forall c\in R,\quad c e_i\in\operatorname{im}A
         \ \Longrightarrow\ c\in\mathfrak p .                         \tag{H}
```
那么
```math
 \operatorname{rank}_K A+d\le n+h .
```

**证明。** 在 $R[T_1,\ldots,T_l]$ 中写 $Y_j=T\cdot A_j,\ E_i=T\cdot e_i$，令
$S=R[Y_j,E_i]$ 为这些线性式生成的子代数。此环是 Noether 环。代入 $T=0$ 得到满射 $\epsilon:S\to R$，记 $M=\epsilon^{-1}(\mathfrak m)$，$r=\operatorname{rank}_K A$。

先证 $\operatorname{ht}\ker\epsilon\ge r$。选 $r$ 个在 $K$ 上独立的列，把这些列按顺序送到 $K^r$ 的标准基，扩张成线性映射 $\theta:K^l\to K^r$。对 $s=0,\ldots,r$ 将线性式 $T\cdot v$ 代入成
```math
 \sum_{k>s} \theta(v)_k Z_k\in K[Z_1,\ldots,Z_r].
```
这是对 $T$ 作线性代换后限制到 $S$，各核为素理想。每一步多令 $Z_{s+1}=0$，对应选中列的一次式第一次进入核，故共有 $r$ 次严格包含。末项恰为 $\ker\epsilon$。把 $\mathfrak m$ 下方的素链沿满射 $\epsilon$ 拉回，接在这条链上，得
```math
 r+\operatorname{ht}\mathfrak m\le\operatorname{ht}M.
```

令 $B=(Y_j-a_j,E_i)\subseteq M$，$N=M/B$。普通高度定理的商环形式给出
$\operatorname{ht}M\le n+h+\operatorname{ht}N$。具体地，局部化于 $M$，在模 $B$ 后的局部环取参数系，提升并加上 $B$ 的生成元，所得理想以极大理想为根，应用高度定理即可。

在 $S/B$ 中所有生成元都等于常数，故复合 $R\to S\to S/B$ 亦为满射，且 $N$ 的原像为 $\mathfrak m$。设 $\mathfrak p\subseteq\mathfrak m$ 是包含该满射核的素理想。若 $Av=c e_i$，则 $\sum_j v_j Y_j=c E_i$。模 $B$ 得
```math
 0=\sum_j v_j a_j=c\ell(e_i)\quad\text{于 }S/B .
```
因 $\ell(e_i)\notin\mathfrak p$，这证明了 (H)。把 $N$ 下方的最长素链拉回，链首的高度至少 $d$，所以 $d+\operatorname{ht}N\le\operatorname{ht}\mathfrak m$。合并三个不等式并消去有限的 $\operatorname{ht}N$ 即得结论。

## 2. 剩余域上节省的维数

若 $\mathfrak m$ 是极大理想，记 $k=R/\mathfrak m$，则在同样假设下有
```math
 \operatorname{rank}_k\bar A+d\le n .
```
取 $s=\operatorname{rank}_k\bar A$ 个模 $\mathfrak m$ 独立的主元列。我们能把 $\ell$ 改成模 $\mathfrak m$ 与它相同的泛函 $g$，使 $g$ 在这些列上严格为零。

这里给出无需除法的消元。对选定列数作归纳。取最后一列 $x$，在 $k^l$ 上选泛函，送 $\bar x$ 到 $1$ 而在其余主元列上为零，逐坐标提升至 $R$。对这个提升和 $\ell$ 分别用归纳假设清除前面的列，得到 $u,w$。于是 $u(x)\equiv1,\ w(x)\equiv0$。取 $g=u(x)w-w(x)u$，即同时满足同余条件与全部消元条件。

取由其余 $n-s$ 个 $g(A_j)$ 生成的理想，在 $\mathfrak m$ 内取它的一个极小上素理想 $\mathfrak p$。若 $Av=c e_i$，则 $c g(e_i)\in\mathfrak p$，而 $g(e_i)\notin\mathfrak m$。于是 (H) 成立，故 $d\le\operatorname{ht}\mathfrak p\le n-s$。

## 3. 七边形给出多少个独立关系

令 $\zeta_t=e^{2\pi i/t}$，$7\mid m$，$b=\varphi(m)/6$。在 $0\le a<b$ 取 $o_a=\zeta_m^a$，其余六顶点为 $x_{ai}=o_a\zeta_7^i$，$1\le i\le6$。全部 $6b$ 个差 $x_{ai}-o_a$ 在 $\mathbb Q$ 上独立。事实上 $\mathbb Q(\zeta_m)$ 对 $\mathbb Q(\zeta_7)$ 的次数为 $b$，故前 $b$ 个连续幂独立。而 $\zeta_7^i-1$ 的一个关系给出次数至多六且在 $1$ 处取零的多项式，它若是 $\Phi_7$ 的倍数便只能为零。

对每个 $a$，把旋转后的相邻端点方程从 $o_a$ 起逐边相加。用 $X^z$ 表示指数为 $z$ 的单项式，略去下标 $a$，便得到
```math
 (X^x-X^o)e_a + (X^{-x}-X^{-o})e'_a\in\operatorname{im} A .
```
这里 $A$ 是带平移矩阵，$e_a,e'_a$ 是正、负视角的指示列。令 $L\subset\mathbb C$ 为包含所用有限个指数的有限生成加法子群。取指数时要包括矩阵、右端、顶点以及所选解的全部支撑。这样可在 Noether 整环 $R=\mathbb Z[L]$ 中进行上述运算。它是有限多个 Laurent 变量的整系数多项式环。取极大理想 $\mathfrak m=\ker(X^v\mapsto1,\ \mathbb Z\to\mathbb F_5)$。坐标和泛函 $\ell$ 在每列的值模 $\mathfrak m$ 为五，在 $e_a$ 上为七或十四，满足前两节的条件。

任取满足 (H) 的 $\mathfrak p\subseteq\mathfrak m$。固定一组，对 $x,y$ 两式交叉相乘消去 $e'_a$。所得 $e_a$ 的系数属于 $\mathfrak p$，再乘单位 $X^x X^y X^o$ 得
```math
 (X^x-X^o)(X^y-X^o)(X^y-X^x)\in\mathfrak p .
```
因此模 $\mathfrak p$ 后，各组七个顶点的单项式至多取两个值。除 $o$ 外每组至多再选一个代表 $x_*$。将每个顶点减去其同值类的代表，所得向量 $v$ 都有 $X^v-1\in\mathfrak p$。把这些向量补上各组至多一个 $x_*-o$，能张成原有的 $6b$ 个独立差，所以前者的秩至少 $5b$。若所有 $e'_a=0$，则可直接使用 $x-o$，秩为 $6b$。

**从独立差到高度。** 若 $v_1,\ldots,v_d$ 独立且 $X^{v_j}-1\in\mathfrak p$，取有理线性泛函 $w_j$ 满足 $w_j(v_k)=\delta_{jk}$，置 $p_s(z)=\sum_{j>s}w_j(z)v_j$。在系数环 $R/\mathfrak p$ 的加法群代数 $(R/\mathfrak p)[\mathbb C]$ 中作代换
```math
 X^z\longmapsto (X^z\bmod\mathfrak p)\,Y^{p_s(z)},\qquad 0\le s\le d .
```
目标是整环，因为有限支撑可用复数加法群的字典序取首项。各核为素理想，且令 $Y^u=1$ 说明它们都包含于 $\mathfrak p$。由 $p_{s+1}p_s=p_{s+1}$ 知核递增，而 $X^{v_{s+1}}-1$ 恰在这一步进入核。故 $\operatorname{ht}\mathfrak p\ge d$。

在前两节取 $h=b$，分别代入 $d=5b$ 或 $6b$，得到带平移矩阵在分式域上的核维数 $r_*$ 和模五去平移矩阵的核维数 $d_5$ 满足
```math
 \boxed{r_*\ge4b,\quad d_5\ge5b.}\qquad
 D_-=\varnothing\ \Longrightarrow\ \boxed{r_*\ge5b,\quad d_5\ge6b.}
```
这里嵌入更大的分式域不会改变秩。任何域上代入 $X^z=1$ 也不会提高秩，因为原来为零的子式仍为零。整个下界没有使用 $5\nmid m$。若要用普通 Fourier 基在特征五分块，须另查半单性。

## 4. 坐标变换和删列的检查

若把原型和母图的坐标原点分别移动 $v,u$，新矩阵为左右可逆单项式对角阵乘以旧矩阵。变换后只要将右端列也按同一基变换处理，分式域秩和剩余域秩都不变。后面若在 Laurent 环上找出一些核向量，且其在准备删掉的坐标上组成可逆方阵，就能用保留的列写出被删的列。于是像不变而核维数恰好减少删掉的列数。仅有分式域上线性相关还不能据此在局部环上删列。

另一种操作是只保留某个有理子空间与整数格之交的一组基。这时无须保持整个像。必须证明所有用到的端点方程在新变量下仍有解，而且模五的首行泛函仍消去新列。局部角度赋值的张成论证逐项检查了这两个条件。
