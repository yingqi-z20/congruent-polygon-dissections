# 不依赖平移矩阵可逆性的边界矩引理

> 研究稿，未经同行评审 · [结果导读](../RESULTS.md) · [复核范围](../VERIFICATION.md) · [在先工作](../PRIOR-ART.md)

本文沿用[有限角工具](../triangle_more/result/finite-tools.md)的记号，但撤去其中 $D\not\equiv0$ 的假设。七个保向放置为 $u_i z+t_i$，朝向生成 $\mu_m$，$m>6,\ 6\mid m$。取 $\omega=e^{2\pi\mathrm i/3},\ s=\omega^2,\ K=\mathbb Q(\zeta_m)$。由[角点伙伴](../triangle_more/result/partners.md)已选取含大顶点的原型，使前两项为恒等及绕大三角形中心的 $120^\circ$ 旋转。于是
```math
       (u_0,t_0)=(1,0),\qquad (u_1,t_1)=(\omega,0),\qquad
       A(j)=\sum_i u_i^j,\quad d_i=t_i/u_i .
```
大三角形中心是原点，记大三角形为 $T$，原型为 $P$。凡 $t_i=0$，必有 $u_i\in\{1,\omega,s\}$，因为大顶点是 $T$ 中仅有的最大模长点。

**定理。** 对所有 $3\mid j$，有 $A(j)\ne0$，并且 $A(1)\ne0$。若 $A(\ell)=0,\ \ell\equiv1\bmod3$，则[有限角工具引理 2](../triangle_more/result/finite-tools.md)的一阶条件及混合二阶条件全部成立。特别地，每个七项消失和 $\sum u_i^\ell=0$ 都由一个等边三元组和两对相反数构成。

## 1. 混合方向的端点矩

取一族单射加性映射 $f_k$，下标 $k$ 与 $m$ 互素，满足
```math
         f_k(\alpha x)=\sigma_{-k}(\alpha)f_k(x)
                   \quad (\alpha\in K),\qquad
         \sigma_j(\zeta_m)=\zeta_m^j .
```
可以取 $f_{-1}(x)=x,\ f_1(x)=\bar x$，其他映射只需在所有有关点的有限维 $K$ 线性空间上选基，再对基坐标施以上述域自同构。下面除 $-1$ 外，只使用 $k\equiv1\bmod3$ 的下标。记
```math
     (v_k)_i=f_k(d_i),\qquad c_i=u_i^\ell,\qquad
     E(a)=\sum c_i a_i,\quad Q(a,b)=\sum c_i a_i b_i,\quad
     H_k(a)=\sum c_i u_i^k a_i,\quad B_k=A(\ell+k) .
```

对任意偶数 $r$，把区域 $P$ 的每条边界线段 $x\to y$ 取内侧在左的方向，令 $n$ 为该段的单位外法向。定义
```math
 W(P)=\sum_{x\to y} n^r
        \left(\exp \sum z_k f_k(y)-\exp \sum z_k f_k(x)\right).
```
只需有限多个变量 $z_k$。沿共线分段可望远镜相消，内部边界因为两向法向的 $r$ 次幂相同且起终点相反也相消。无需 $f_k$ 连续或保持任意直线。取有关点空间时，包含将全部边叠加细分所需的点及其逆像。

对下标列表 $I$，写 $W_I$ 为对相应变量求导后在零处的值，$W_\varnothing=0$。母图对应值记为 $T_I$。令 $\nu=r-\sum_{k\in I} k$，由分割得到
```math
  A(\nu) W_I+
  \sum_{J\subsetneq I}\left(\sum_i u_i^\nu
               \prod_{k\in I\setminus J}(v_k)_i\right) W_J=T_I.    \tag{1}
```
子列表按位置选取，重复下标要计重数。因 $f_k(t_i)=u_i^{-k}f_k(d_i)$，所有项中 $u_i$ 的次数均为 $\nu$。

当 $3\nmid\nu$ 时，$T_I=0$。若 $3\mid\nu$，且 $\sum_{k\in I} k\not\equiv0\bmod3$，则 $T_I\ne0$。事实上取母图一条边 $x\to\omega x$，它的两个端点在所求导数中的单项式比为 $\omega^{-\sum k}$，且每个因子非零。旋转另两条边后贡献相同。

取单个下标 $I=(1)$ 与 $r=j+1$，立刻得到所有奇数 $j$ 满足 $3\mid j$ 时 $A(j)\ne0$。

## 2. 奇数奇异频率及实际朝向之和

设 $A(\ell)=0,\ \ell\equiv1\bmod3$，本节先设 $\ell$ 为奇数。要证的三个恒等式为
```math
\begin{aligned}
 E(d)&=0,                                                        \tag{2}\\
 B_k Q(v_k,v_k)&=2E(v_k)H_k(v_k),                               \tag{3}\\
 B_k B_l Q(v_k,v_l)&=B_l E(v_k)H_k(v_l)+B_k E(v_l)H_l(v_k).     \tag{4}
\end{aligned}
```
式 (3)、(4) 中 $k,l$ 都与 $m$ 互素，且模 3 为 1。

先用 $r=\ell+3k$ 写关于 $z_k$ 的前三阶式子。由第 1 节 $W_k\ne0$，再有
```math
 B_k W_{kk}=-2H_k(v_k)W_k,\qquad
 E(v_k)W_{kk}+Q(v_k,v_k)W_k=0 .
```
于是 (3) 成立。用 $r=\ell+2k+l$ 时，$W_k,W_l$ 都非零，并且
```math
\begin{aligned}
 B_l W_{kk}&=-2H_l(v_k)W_k,\\
 B_k W_{kl}&=-H_k(v_k)W_l-H_k(v_l)W_k,\\
 0&=2E(v_k)W_{kl}+E(v_l)W_{kk}
                 +Q(v_k,v_k)W_l+2Q(v_k,v_l)W_k .
\end{aligned}
```
最后一式乘 $B_k B_l$，代入前两式后，$W_l$ 的系数由 (3) 消去，余下即 (4)。未除以 $B_k$ 或 $B_l$。

若可取 $k$ 使
```math
                       A(\ell-1+k)\ne0,\qquad A(\ell+k)\ne0,     \tag{5}
```
就用 $r=\ell-1+2k$。此时 $W_k=0,\ W_{-1}\ne0,\ W_{kk}\ne0$。最后一项由 $A(\ell-1)W_{kk}=T_{kk}\ne0$ 得到。混合导数给出
```math
\begin{aligned}
 B_k W_{-1,k}&=-H_k(v_k)W_{-1},\\
 E(d)W_{kk}+2E(v_k)W_{-1,k}+Q(v_k,v_k)W_{-1}&=0 .
\end{aligned}
```
由 (3) 及 (5) 消去后两项，即证 (2)。

### 2.1 先排除 $A(1)=0$

若 $A(1)=0$，由[七项消失和分型](../triangle_more/result/finite-classes.md)第 6 节的分组论证，只可能是三元组和两对相反数，或
```math
      1,\ \omega,\ \rho,\ \omega\rho,\ -s\rho^2,\ -s\rho^3,\ -s\rho^4
                                                               \tag{6}
```
其中 $\rho$ 是本原五次单位根。该处的分型这里只需 $A(3)\ne0$。第一种已被[实际三元组的排除](actual.md)处理。

第二种情形 $m=30$。频率 $\ell=1,7,13,19$ 都使 $A(\ell)=0$。当 $\ell=1$，(2) 是由形心求和得到的 $\sum_i t_i=0$。对其余三者，选 $k\equiv1\bmod6,\ k\equiv1-\ell\bmod5$。这些 $k$ 都与 30 互素。因为 $\ell-1+k$ 是模 6 为 1 的 5 的倍数，所以 $A(\ell-1+k)=-5s\ne0$。而 $\ell+k$ 为偶数且模 3 非零，朝向取该次幂后只生成奇阶群。奇阶单位根的七项消失和若含 $1,\omega$ 或 $1,s$ 则不可能。这也由同一短消失和分组论证给出，能拆开时须有相反数对，不能拆开时仅有正七边形或含偶阶比值的型。故 (5) 成立，四个频率均有 (2)。

把 (2) 写成 $\rho^\ell$ 的多项式，
```math
 \rho^\ell(d_2+\omega d_3)
      -s(\rho^{2\ell}d_4+\rho^{3\ell}d_5+\rho^{4\ell}d_6)=0 .
```
次数至多 4，常数项为零，另有四个非零不同根，故恒为零。于是 $t_4=t_5=t_6=0$，违反开头的角点观察。遂证 $A(1)\ne0$。

### 2.2 一般奇数频率

现在 $A(j)\ne0$ 对每个与 $m$ 互素的 $j$ 都成立，因其为 $A(1)$ 的域共轭。取 $k\equiv1\bmod3$，并令 $k\equiv-\ell$ 模 $m$ 中的全部 2 幂部分。对 $m$ 的其余素因子 $p\ge5$，避开 $0,1-\ell$ 两个剩余类。由中国剩余定理可以这样取 $k$。于是 $k,\ell-1+k$ 都与 $m$ 互素，而 $\ell+k$ 对应奇阶像群，仍含 $1,s$。与上段一样得到 (5)，故 (2) 对所有奇数奇异频率成立。

## 3. 偶数奇异频率

先看任意 $3\mid j$ 的偶数。可取模 3 为 1 的单位 $k$，使 $j+k$ 也是模 $m$ 的单位，只须对素数 $p\ge5$ 避开 $0,-j$。在 (1) 中令 $r=j+2k$。由 $A(j+k)\ne0$ 有 $W_k=0$，从 $A(j)W_{kk}=T_{kk}\ne0$ 得 $A(j)\ne0$。

设 $A(\ell)=0$，$\ell\equiv1\bmod3$ 为偶数。令 $r=\ell-2$，对下标 $-1$ 用 (1) 得 $W_{-1}\ne0,\ 2E(d)W_{-1}=0$，因此 (2) 得证。这样奇偶两种情形都已知 (2)。还得到一个以后也用到的结论
```math
                    B_k=0\quad\Longrightarrow\quad H_k(v_l)=0
                          \quad\text{对所有上述 }l .             \tag{7}
```
事实上，此时频率 $-l^{-1}(\ell+k)\bmod m$ 也奇异且模 3 为 1。对该频率下的 (2) 使用半线性映射 $f_l$ 即得 (7)。

由 (7)，只须在 $B_k B_l\ne0$ 时证明 (3)、(4)。对任意两个满足此非零条件的下标 $a,b$ 定义
```math
 R_{ab}=Q(v_a,v_b)-\frac{E(v_a)H_a(v_b)}{B_a}
                         -\frac{E(v_b)H_b(v_a)}{B_b}.
```
允许 $a=b$。目标为 $R_{kl}=0$。

取模 3 为 1 的单位 $t$，使
```math
       \ell+t,\quad \ell+3t,\quad \ell+k+2t,\quad
             \ell+l+2t,\quad \ell+k+l+t                             \tag{8}
```
全是模 $m$ 的单位。模 2、3 已自动满足。对素数 $p\ge7$，连同 $t\ne0$ 只须避开至多六个剩余类。模 5 的选取如下，行号为 $\ell/k\bmod5$，列号为 $l/k\bmod5$，表内填 $t/k\bmod5$，逐项代入可验。

| |1|2|3|4|
|---|---:|---:|---:|---:|
|0|1|1|3|1|
|1|1|2|1|1|
|2|2|2|2|4|
|3|1|1|1|1|
|4|3|4|3|3|

依次取四下标列表 $I=(t,t,t,t),(k,t,t,t),(l,t,t,t),(k,l,t,t)$。每次用 $r=\ell+\sum_{a\in I}a$。由 (8) 和 $A(1)\ne0$，所有一阶导数 $W_a$ 都为零。二阶 $W_{ab}$ 都非零，因为对应频率是 3 的倍数，且母图二阶项非零。三阶导数的频率为 $\ell+a$，其中 $a$ 是未选的那个位置，故
```math
 B_a W_{bcd}=-H_a(v_b)W_{cd}-H_a(v_c)W_{bd}-H_a(v_d)W_{bc}.
```
代入四阶式得到
```math
                    \sum_{\{a,b\}\subset I} R_{ab} W_{cd}=0,     \tag{9}
```
按四个位置选两个，共六项，$\{c,d\}$ 是余下两位置。四次分别得
```math
               R_{tt}=0,\quad R_{kt}=0,\quad R_{lt}=0,\quad R_{kl}=0 .
```
这同时包括 $k=l$ 的情形，遂证 (3)、(4)。

最后，若一个奇异频率给出的七项不是三元组加相反对，由[初步分型第 6 节](../triangle_more/result/finite-classes.md)同样只能是 (6)，因为现在已知一切 $A(3\ell)\ne0$。对 $\ell,7\ell,13\ell,19\ell$ 使用 (2)，重复第 2.1 节的四次多项式论证，再次得到 $t_4=t_5=t_6=0$ 的矛盾。定理得证。

## 4. 没有逆矩阵时的高阶展开

这里补充[有限角三项和四项分型](../triangle_more/result/finite34.md)第 4 节的替代论证。假定前三个运动构成绕母图中心的实际三重旋转轨道，末四项在改变原型后恰是该文第 3 节的式 (3)
```math
               (1,1),\quad(\kappa,-1),\quad
               (\epsilon,\theta),\quad(\epsilon\kappa,-\theta).
```
取 $n\equiv2\bmod3,\ n\equiv b\bmod2b,\ j=n-5$，其中 $\epsilon$ 的阶是 $2b,\ 3\nmid b,\ b>1$。沿用该文的两种 $\kappa,\theta$。前三个运动在每个不被 3 整除的输出频率处都没有贡献。现在说明无需 $D\ne0$ 也能逐项使用该文式 (4) 和第 4.2 节的混合式。

若 $j$ 是奇数，取
```math
           V(z,y)=\int_{\partial P} n_x^j e^{zx+y\bar x}\,ds_x
```
其中 $n_x$ 是外法向。$V(0,0)\ne0$，因为母图取值非零。令 $v_t=[z^t]V(z,0)/V(0,0)$，直接代入四个运动，取次数 $t$ 即为相应公式。混合项 $z^2 y$ 的运动贡献同样是 $u^{j+1-a+c}t_0^a\bar t_0^c/(a!c!)$ 乘相应低阶系数，故 $b=2$ 时的混合公式也成立。

若 $j$ 为偶数，则 $b$ 为奇数且 $b\ge5$。用本篇第 1 节 $r=j-2$ 的端点量，只保留下标 $-1$ 的变量 $z$。因为 $j-1=n-6$ 不被 3 整除，
```math
                A(j-1)=(1+\kappa^{j-1})(1+\epsilon^{j-1})\ne0 .
```
第一因子非零由 $\kappa$ 的三次单位根部分非平凡得到。第二因子若为零，则 $\epsilon^6=1$，与 $b\ge5$ 矛盾。于是 $W_{-1}=0$，$W_{-1,-1}\ne0$。把端点量 $W(P)$ 除以 $z^2$ 得到常数项非零的解析函数 $V(z)$。相应的运动变换因子由 $u^{j-2}$ 变成 $u^j$，故 $v_t=[z^t]V(z)/V(0)$ 仍满足该文式 (4)。因此该文第 4 节的三种矛盾都不需要平移矩阵可逆。
