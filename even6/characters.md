# 正两倍素数边形六等分的方向限制

> 研究稿，未经同行评审 · [结果导读](../RESULTS.md) · [复核范围](../VERIFICATION.md) · [在先工作](../PRIOR-ART.md)

本节研究六个刚体运动取特定形式时，哪些参数不可能给出等分。结论适用于任意有限多边形分割，不限定切线方向和顶点数域。它还没有排除任一正多边形的所有六等分方案。

## 1. 结论

设 $p\ge7$ 为素数，$n=2p$，$\zeta=\exp(\pi i/p)$，$P$ 为顶点 $D\zeta^j$ 的正 $n$ 边形，其中 $D>0$。令 $S$ 为任一母图反射，$R$ 为绕原点的旋转，考虑六个运动
```math
       \pm I,\qquad \pm S,\qquad \pm g,\qquad g(x)=Rx+T.
       \tag{1}
```
这里 $\pm g$ 表示 $g(x)$ 和 $-g(x)$。设同一个原型的六幅像恰好分割 $P$，每幅像允许为有限个闭多边形的并，各幅像内部两两不交。

**定理 A**　必有 $T\ne0$，而且
```math
   \mathbb Q(\zeta+\zeta^{-1})\subseteq\mathbb Q(R).
```
特别地，$R$ 是代数数。若 $R$ 有有限阶，其阶一定是 $p$ 的倍数。

**定理 B**　若 $R$ 是母图的旋转对称，则向量 $T$ 的方向满足
```math
                      ST/T\in\mathbb Q(\zeta).
```
进一步，若 $T$ 沿着母图的某条对称轴，写
```math
   ST=\pm R^hT,\qquad h\in\mathbb Z/p\mathbb Z.
```
则对某个符号有
```math
               (1\pm\zeta)D/T\in2\mathbb Z[\zeta]. \tag{2}
```
同时 $h$ 只能取下列值，表中没有断言保留的值都可行。

| 素数 | 对 $h$ 的限制 |
|---|---|
| $p=7$ | $h\ne-2$ |
| $p=11$ | $h\in\{0,-1,-3,-4,3,4\}$ |
| $p\ge13$ | $h\in\{0,-1,-3,-4\}$ |

因此，对于正 $2p$ 边形、$p\ge13$，在六个动作为 (1)、$R$ 是母图旋转、$T$ 沿着对称轴的条件下，可以排除 $p$ 种相对角度中的 $p-4$ 种，且不依赖 $D$ 和 $|T|$ 的比值。

## 2. 旋转的必要条件

沿用[端点计数](obstruction.md)中的可加量。对无向法线 $\ell$ 和点 $x$ 指定权 $w(\ell,x)$。边界按区域在左定向，每条从 $x$ 到 $y$ 的边记为 $w(\ell,x)-w(\ell,y)$。内部边互相抵消，反向等距运动的像还要乘一个负号。权可以在整数或有限域中取值。

若 $T=0$，在端点计数定理 1 中取 $\Lambda=\{0\}$ 即得矛盾，因为 $6\nmid4p$。以下设 $T\ne0$。将 $S$ 换成 $-S$ 不改变 (1)，而 $p$ 为奇数，所以可以让 $S$ 的轴通过某条边的中点。旋转坐标使这条边起于 $D$、终于 $\zeta D$，从而 $Sx=\zeta\bar x$。这里的坐标变动为乘以 $\zeta$ 的幂，因而不影响定理中的结论。

若 $\langle R,-1\rangle$ 含某个 $\zeta^j$ 且 $p\nmid j$，则 $\mathbb Q(R)$ 含 $\zeta$。余下假设不含。取群
```math
 G=\langle R,S,-I\rangle,\qquad
 \Lambda=\mathbb Z[R,R^{-1}]T+\mathbb Z[R,R^{-1}]ST .
```
$\Lambda$ 对 $G$ 不变。令 $\ell_j$ 为从 $D\zeta^j$ 到 $D\zeta^{j+1}$ 的边的无向法线。$G\ell_j$ 所含母图法线只有 $\ell_j,\ell_{-j}$，下标模 $p$。对 $j\ne0\bmod p$，$\ell_j$ 在 $G$ 内的稳定子只有 $\pm I$，否则某个 $R^a S$ 会固定 $\ell_j$，给出 $R^a=\pm\zeta^{2j}$。

将相差 $\Lambda$ 或互为相反数再相差 $\Lambda$ 的点归为一类，记作 $[x]$。若 $j\ne0$，取 $F$ 为 $[D\zeta^j]$ 这个类的示性函数。令
```math
   w(V\ell_j,x)=\det(V)\, F([V^{-1}x]),\qquad V\in G,
```
其余法线的权为零。此定义良定，且六幅像的端点和相等。若 $[D\zeta^j]\ne [D\zeta^{j+1}]$，两条相对边及其镜像在 $P$ 上的贡献共为 $4$，与 $6\nmid4$ 矛盾。$j=0$ 时把 $F$ 改为起点类与终点类示性函数之差。它在稳定子中的反射 $\pm S$ 下反号，此时两条相对边的总贡献也是 $4$，同样矛盾。

于是对每个 $j\bmod p$，至少有一个符号满足
```math
                  (1\pm\zeta)D\zeta^j\in\Lambda. \tag{3}
```
至少有三个不同的 $j$ 使用同一符号。由于 $\Lambda$ 在 $K=\mathbb Q(R)$ 上张成空间的维数至多为二，得到 $\zeta$ 的三个幂在 $K$ 上线性相关。

记 $\eta=-\zeta$，它是本原 $p$ 次单位根。若 $[K(\eta):K]\ge3$，可取三个不同的 $K$ 自同构，把 $\eta$ 分别送到 $x_1,x_2,x_3$。这是因为 $K(\eta)$ 是 $X^p-1$ 的分裂域。令 $0\le a<b<c<p$ 为三个相关的幂次。则
```math
               \det(x_i^a,x_i^b,x_i^c)_{i=1,2,3}=0.
```
但该行列式作为整系数多项式，是 $\prod_{i<j}(x_j-x_i)$ 乘一个整系数多项式。商在 $(1,1,1)$ 的值为 $(b-a)(c-a)(c-b)/2$，由三个幂函数在 $1$ 处的零、一、二次泰勒系数取行列式即得。在 $\mathbb Z[\eta]/(1-\eta)\simeq\mathbb F_p$ 中，$x_i$ 都是 $1$，故商非零。三个 $x_i$ 不同，行列式也非零，矛盾。

这就得到 $[K(\eta):K]\le2$。若次数为二，唯一非平凡自同构在 $\eta$ 上为取逆，故 $\zeta+\zeta^{-1}\in K$。次数为一时结论显然。因实分圆子域的次数 $(p-1)/2>1$，$K$ 不能是单变量有理函数域，故 $R$ 为代数数。若 $R$ 为 $q$ 次本原单位根且 $p\nmid q$，由分圆域次数公式
```math
         [K(\eta):K]=\varphi(pq)/\varphi(q)=p-1,
```
仍为矛盾。定理 A 得证。这里使用的分圆多项式基本性质可参见 [Keith Conrad 的 Cyclotomic Extensions](https://kconrad.math.uconn.edu/blurbs/galoistheory/cyclotomic.pdf)。

## 3. 模三端点权

以下假定 $R$ 是母图的旋转。由定理 A，$\pm R$ 中恰有一个阶为 $p$，记为 $\rho$。仍在 $Sx=\zeta\bar x$ 的坐标下。写
```math
  B=D,\qquad C=\zeta D,\qquad e_i=\rho^{-i}T,\quad i\in\mathbb Z/p\mathbb Z.
```
在本节先假定 $ST=\pm R^hT$，置 $d=h+2$，则 $Se_i=\pm e_{-i-h}$。向量 $e_i$ 在整数上的关系，除去整体倍数，仅有 $\sum_i e_i=0$。这是本原 $p$ 次单位根的最小多项式给出的。所以若 $\epsilon_i\in\{1,-1\}$ 且 $\prod_i\epsilon_i=1$，在加法群
```math
              \Lambda=T\mathbb Z[\zeta]
```
上有特征 $\chi:\Lambda\to\{\pm1\}$，满足 $\chi(e_i)=\epsilon_i$。也就是说 $\chi$ 将加法变为乘法。

下面所有权的运算都在 $\mathbb F_3$ 中进行。找一列 $H_i$ 满足
```math
 \epsilon_{i-1}H_{i-1}+H_i+\epsilon_{i-d+1}H_{i+1}=0,\qquad
 \sum_i H_i\ne0. \tag{4}
```
定义
```math
 F_i=\epsilon_iH_i,\qquad
 G_{-i}=F_i+H_{i+1}=-\epsilon_{i-h}H_{i+2}.
```
最后一个等号用到 (4) 在下标 $i+1$ 的等式。称 $j$ 为自由下标，若
```math
                         H_j=H_{j+d}=0. \tag{5}
```
取复平面上的偶函数 $\psi$，要求对每个非自由下标 $j$ 有
```math
                     \psi(X+e_j)=\epsilon_j\psi(X). \tag{6}
```
这也自动适用于 $-e_j$。

**关键结论**　在分割存在的条件下，必有 $\psi(B)=\psi(C)$。

为证此点，按顺序将无向法线标记为 $\rho^i\ell_0$。定义
```math
 w(\rho^i\ell_0,\rho^i X)=f_i(X)=F_i\psi(X)+G_i\psi(SX),
```
其他法线权为零。这些法线与其补集分别对 (1) 的线性部分不变。若 $F_i\ne0$ 则 $H_i\ne0$，若 $G_i\ne0$ 则 $H_{2-i}\ne0$，而 $2-i=(-i-h)+d$。所以 $f_i(X+e_i)$ 中每个非零项的平移都可按 (6) 化成符号乘法。

六幅像对原型某一端点的权，计入反射产生的负号后，总和为
```math
           2\bigl(f_i(X)-f_{-i}(SX)+f_{i+1}(X+e_{i+1})\bigr).
```
此处 $R$ 若为 $-\rho$，用偶性及 (6) 即得同式。括号中 $\psi(X)$ 的系数为
$F_i-G_{-i}+\epsilon_{i+1}F_{i+1}=0$。$\psi(SX)$ 的系数为
$G_i-F_{-i}+\epsilon_{-i-1-h}G_{i+1}=0$。因此母图的端点和为零。另一方面，母图在每条法线方向有两条相对边，且 $SB=C$，$SC=B$，故这个和为
```math
 2\sum_i(F_i-G_i)(\psi(B)-\psi(C))
       =-2\left(\sum_i H_i\right)(\psi(B)-\psi(C)).
```
由 (4) 得关键结论。

## 4. 从权得到整除性和不可能性

对 $\Lambda=T\mathbb Z[\zeta]$，由[端点计数定理 1](obstruction.md) 得到 $C-\sigma B\in\Lambda$ 对某个 $\sigma\in\{\pm1\}$ 成立。若 $2B\in\Lambda$，则 $B\in\Lambda$。事实上 $\zeta-\sigma$ 在 $\mathbb Z[\zeta]/2\mathbb Z[\zeta]$ 中可逆，因为 $\Phi_{2p}(1)$ 为奇数。将 $C-\sigma B\in\Lambda$ 乘二后取模即可。

先不利用自由下标。令 $\psi(\pm B+\gamma)=\chi(\gamma)$，$\gamma\in\Lambda$，其余取零。若两类有重合，则 $B\in\Lambda$ 且 $\chi(2B)=1$，故定义无歧义。此函数满足 (6)，从而
```math
                            \chi(C-\sigma B)=1. \tag{7}
```

以下给出 (4) 的符号表。$N$ 是 $\epsilon_j=-1$ 的下标集，字符串从下标零起列出 $H$。$1^r$ 或 $2^r$ 表示对应数字重复 $r$ 次。

| $h$ | $N$ | $H$ |
|---|---|---|
| $0$ | $0,2,3,5$ | $110220\,1^{p-6}$ |
| $1$ | $0,1,3,4$ | $110220\,1^{p-6}$ |
| $2\le h\le p-4$ | $0,3$ | $1102\,1^{h-2}\,20\,1^{p-h-4}$ |
| $-3,\ p=7$ | $0,1,3,4$ | $0110212$ |
| $-3,\ p\ge11$ | $0,1,3,7$ | $01102102\,1^{p-9}\,2$ |
| $-2$ | $0,2,3,5$ | $102201\,2^{p-6}$ |
| $-1$ | $0,3$ | $1222\,1^{p-4}$ |

逐行代入可核对 (4)。在含有变长字符串的各行，只需在 $H$ 不为背景值的位置、其相邻位置、$N+1$ 和 $N+d-1$ 处代入。在第三行，偏离背景值 $1$ 的位置为 $2,3,h+2,h+3$，若两段间或循环末端间隔为零，按同一公式代入仍成立。各行 $\sum H_i$ 均为 $p$ 或 $-p$ 模三。

每个 $N$ 的循环平移也给出 (4) 的解。这些符号特征一起区分 $\Lambda/2\Lambda$ 的元素。确实，在 $\mathbb F_2[x]$ 中，$\sum_{j\in N}x^j$ 与 $x^p-1$ 的最大公因子总为 $x+1$。前三类多项式分别具有因式分解 $(1+x)^3(1+x+x^2)$、$(1+x)^2(1+x+x^2)$、$(1+x)(1+x+x^2)$。剩余一个多项式 $1+x+x^3+x^7$ 为 $(1+x)(1+x+x^2)(1+x+x^4)$，最后一个因子整除 $x^{15}-1$，在 $1$ 处不为零。因此循环平移在 $\mathbb F_2^p$ 中张成全部偶重量向量。把 $C-\sigma B$ 写成 $e_i$ 的整数线性组合，(7) 迫使系数的奇偶性全部相同。由于 $\sum e_i=0$，可使它们全部为偶数，得到 (2)。

**两个自由下标就给出矛盾。** 设 $j,k$ 是不同的自由下标，取同态 $\phi:\Lambda\to\mathbb Z$，在 $e_j,e_k$ 上的值分别为 $1,-1$，其余为零。连同符号表或 (4) 的任一解做循环平移，还可取所有 $\phi_r$，其中两个非零值所在下标变为 $j+r,k+r$。

* 若 $2B\notin\Lambda$，取 $\psi(\pm B+\gamma)=\chi(\gamma)1_{\phi(\gamma)=0}$，其余取零。由 (6) 和关键结论得 $\phi(C-\sigma B)=0$。这对每个 $\phi_r$ 都成立，故 $C-\sigma B$ 写成 $e_i$ 的整数线性组合时，任意相距 $k-j$ 的系数相等。因 $p$ 为素数，全部系数相等，故 $C=\sigma B$，矛盾。
* 若 $B\in\Lambda$，在 $\Lambda$ 上取 $\psi(x)=\chi(x)1_{|\phi(x)|=|\phi(B)|}$，其余取零。关键结论给出 $|\phi_r(B)|=|\phi_r(C)|$。而 $C=\pm\rho^a B$，其中 $a\ne0\bmod p$，故所有 $|\phi_r(B)|$ 相同。又 $\sum_r\phi_r(B)=0$ 且 $p$ 为奇数，迫使每个 $\phi_r(B)=0$。同上得 $B=0$，矛盾。

在 $h=-2$ 这行，$d=0$，自由下标可取 $1,4$。其他排除的角度将在下一节处理。

## 5. 大多数相对角度都有两个自由下标

目标为 $3\le d\le p-3$，其中 $p\ge13$。另包括 $p=11$ 时 $d=3,4,7,8$。

先假定 $p>133$。记 $a=d-1$。在模 $p$ 的下标中取 $1\le l\le8$ 使
```math
                   Z=\{0,-d,-la,-la-d\}
```
有四个元素且任意两个之差都不为 $\pm1,\pm2$。可行的原因是 $la$ 只需避开
$\{0,\pm d\}+\{0,\pm1,\pm2\}$。这个集合至多含七对非零相反数，而 $a,2a,\ldots,8a$ 属于八个不同的相反数对。

以下用二元序列在 $\mathbb F_2$ 内构造符号。记 $X$ 为下标移动算子 $(Xu)_i=u_{i+1}$，$\delta$ 为只在零下标取一的序列。定义
```math
 \begin{aligned}
 z&=(1+X^d)(1+X^{la})\delta=1_Z,\\
 u&=(1+X+X^{a-1})(1+X^d)\sum_{j=0}^{l-1}X^{ja}\delta .
 \end{aligned}
```
它们满足
```math
    (1+X)(1+X^a)u=(1+X^2+X^{d-2}+X^{d-1})z. \tag{8}
```
令 $U$ 为 $u$ 的支集。若 $p-|Z|-2|U\setminus Z|$ 是三的倍数，把 $z,u$ 各自加上同一个平移量 $t$ 下的副本，使得 $Z\cup U$ 与自己的平移本不交，而且合并后的 $Z$ 中两点仍不差 $\pm1,\pm2$。这总能做到，因为 $Z\cup U$ 中的位置形如 $-(ja+k)$，其中 $0\le j\le l+1$、$-1\le k\le2$。$Z$ 中只用 $k=0,1$。所有禁用的 $t$ 都在
```math
        \{ja+k: |j|\le l+1,\ |k|\le3\}
```
中，至多 $19\cdot7=133$ 个。合并不改变 (8)，合并后 $|Z|+2|U\setminus Z|$ 恰好加倍。由于 $3\nmid p$，最终总有 $p-|Z|-2|U\setminus Z|\ne0\bmod3$。

令 $K_i=(-1)^{u_i}$，令 $H_i$ 在 $Z$ 上取零，其余取 $K_i$。这样 $\sum H_i\ne0\bmod3$。对每一项 $\epsilon_j$ 使用以下规则。
```math
 \begin{array}{ll}
 \epsilon_j=K_jK_{j+1}(-1)^{z_{j+2}}, & j\notin Z,\\
 \epsilon_j=K_{j+d-1}K_{j+d}(-1)^{z_{j+d-2}+z_{j+d-1}}, & j+d\notin Z.
 \end{array} \tag{9}
```
两行均适用时，(8) 的第 $j$ 个等式保证给出的符号相等。两行都不适用时 $j$ 是自由下标。至少有 $-d$ 和 $-la-d$ 两个自由下标，所以可以任取自由符号后调整其中一个，使 $\prod\epsilon_i=1$。

最后核对 (4)。若 $i-1,i,i+1$ 均不在 $Z$，三项均为 $K_i$。其中至多一项在 $Z$。若 $i-1$ 在 $Z$，余下两项为 $K_i,-K_i$。若 $i+1$ 在 $Z$，余下两项为 $-K_i,K_i$。若 $i$ 在 $Z$，首尾两项为 $K_i,-K_i$。故 (4) 总成立。

对于 $7\le p\le133$ 的素数，用[标准库核验程序](characters.py)逐个给出 (4) 和 (5) 的证书。运行命令为 `python3 characters.py`。其中第 5 节需要的 1692 组参数，有 861 组用单份公式，810 组用双份公式，另 21 组直接在文件开头给出 $H,\epsilon$ 字符串。程序对每个结果单独检验所有符号、乘积、和、递推式、自由下标数。它也交叉检查第 4 节符号表对应的 1841 组参数。这里的有限计算只做整数和模运算。

故在定理 B 的对应情形下，除表内保留的 $h$ 外，所有其余值都会产生矛盾。

## 6. 任意方向的平移量

若 $ST/T\notin\mathbb Q(\zeta)$，取
```math
    \Lambda=T\mathbb Z[\zeta]\oplus ST\mathbb Z[\zeta],\qquad
    e'_i=\rho^{-i}ST .
```
则 $Se_i=e'_{-i}$。两个直和分量分别只有关系 $\sum_i e_i=0$ 和 $\sum_i e'_i=0$ 及其倍数。[端点计数定理 1](obstruction.md) 仍适用，因为 $\Lambda$ 对 $S,\rho,-I$ 不变，且这三个线性变换生成母图的对称群。故有 $C-\sigma B\in\Lambda$；若 $2B\in\Lambda$ 则 $B\in\Lambda$，理由与第 4 节相同。

取第 4 节 $h=-2$ 一行的 $H,\epsilon$，在两个分量上分别规定
```math
              \chi(e_i)=\epsilon_i,\qquad
              \chi(e'_i)=\epsilon_{i+2}.
```
于是 $\chi(Se_i)=\epsilon_{-i+2}$，恰好满足第 3 节权的计算。对 $e_i$ 的平移要求只在 $H_i\ne0$ 时用到，对 $e'_i=Se_{-i}$ 的要求只在 $G_{-i}\ne0$ 时用到，即 $H_{i+2}\ne0$ 时。

因此可以在第一个分量的 $e_1,e_4$ 上设置第 4 节的 $1,-1$ 同态，其余全部方向取零。还可以单独在第二个分量的 $e'_{-1},e'_2$ 上设置同样的同态。两种同态各自再作全部循环平移。完全沿用第 4 节的证明，就能迫使 $C-\sigma B$ 或 $B$ 的两个直和分量都为零，矛盾。定理 B 证毕。
