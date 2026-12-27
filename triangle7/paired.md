# 居中三份与另外两对的角度筛选

> 研究稿，未经同行评审 · [结果导读](../RESULTS.md) · [复核范围](../VERIFICATION.md) · [在先工作](../PRIOR-ART.md)

**定理。** 在[保向七等分的第一分支](projected.md)中，若有解，则相对朝向群阶 $m=3q$ 必须满足 $q\ge64$。

仍以复平面表示，记 $\omega=e^{2\pi\mathrm i/3}$，大三角形 $T$ 的三个顶点为 $1,\omega,\omega^2$。七份是
```math
 P,\quad\omega P,\quad \omega^2P,\quad
 a(P+d),\quad av(P+d),\quad b(P+e),\quad bw(P+e),
```
由 [projected.md](projected.md) 已知这七个角度生成有限群 $\mu_m$，有共同的整数 $\ell\equiv1\bmod3$ 使 $v^\ell=w^\ell=-1$。原型 $P$ 可以是任意不连通的有限闭多边形并，含顶点 1，各份内部两两不交。

## 1. 精确计数消失频率

由[共用偏移量的排除](centered-one.md)可设 $d\ne e$。令 $N$ 为 $v,w$ 两个阶的最小公倍数。两个阶都为偶数，含 2 的幂次相同且不被 3 整除。故 $N\mid q,\ 2\mid N,\ 3\nmid N$。由[居中三份与两半转对](../triangle_more/result/sixfold.md)及[四分之一转引理](quarter.md)，可排除 $N=2,4$，因而 $N\ge8$。

令 $A(j)$ 为七个朝向各自取 $j$ 次幂后的和，则
```math
         A(j)=0\qquad\Longleftrightarrow\qquad
                        3\nmid j,\quad j\equiv N/2\pmod N .        \tag{1}
```
事实上由[边界矩引理](boundary.md)，一切 $3\mid j$ 时都有 $A(j)\ne0$。若 $A(j)=0$，取共轭后可设 $j\equiv1\bmod3$。写 $C=a^j(1+v^j),\,D=b^j(1+w^j)$，则引理中的式 (2) 和角度和给出
```math
                          C+D=0,\qquad dC+eD=0.
```
因 $d\ne e$，必有 $v^j=w^j=-1$，解集正是 $j\equiv N/2\bmod N$。反向显然。这一证明也允许 $3\mid q$。特别地，模 $m$ 共有 $2q/N$ 个消失频率。

## 2. 有限角度枚举

取 $\xi=e^{2\pi\mathrm i/m}$，写
```math
 a=\xi^x,\quad b=\xi^y,\quad v=\xi^V,\quad w=\xi^W,\quad
 I=(0,q,2q,x,x+V,y,y+W)\bmod m.
```
设
```math
 A_*(Z)=\sum_{i\in I}Z^i,\quad
 B(Y)=\sum_{i\in I}Y^{i\bmod q},\quad
 E=\prod_{\eta^{q/2}=1}B(\eta),\quad O=\prod_{\eta^{q/2}=-1}B(\eta).
```
$EO\ne0$ 是式 (1) 的直接推论。按重数计
```math
 k_p=\deg\gcd(A_*(Z),Z^m-1)\quad\text{在 }\mathbb F_p[Z]\text{ 中}.
```
由[局部维数障碍](incidence.md)及[一般素数的推广引理 1](../triangle_more/result/finite7/README.md)，
```math
  p\mid EO,\ p\ne3\ \Longrightarrow\ k_p\ge\varphi(m)/2,\qquad
  p\mid O,\ p\ne2,3\ \Longrightarrow\ k_p\ge\varphi(m).          \tag{2}
```
推广引理的记号原先用了 $3\nmid q$。这里直接取 $\chi(\xi)=\eta$ 作为 $\mu_m$ 上的字符，其中 $\eta^q=1,\ B(\eta)=0$ 在 $\overline{\mathbb F}_p$ 中成立。仍有 $\chi(\omega)=1$，若 $\eta^{q/2}=-1$ 则 $\chi(-1)=-1$。推广引理的格秩下界保持 $\varphi(m)/2$ 或 $\varphi(m)$，无需改写成 $\varphi(q)$ 的倍数，因而式 (2) 对 $3\mid q$ 也成立。

程序 [paired_certificate.py](paired_certificate.py) 穷举 $q=8,10,\ldots,62$。程序中只对角度的必要条件做等价化简，几何检验时恢复可能的实际角度。

* 取 $N\mid q$ 满足第 1 节的条件。$V,W$ 为 $m/N$ 的奇数倍，且两个倍数与 $N$ 的共同最大公约数是 1。每对中可交换两项，也可交换两对。函数 pairs 按这两个操作及模 $m$ 同乘任一单位，取字典序最小的 $(V,W)$。
* 固定这两个指数后，函数 views 遍历 $0\le x,y<m$。要求 $\gcd(x,y,V,W,q)=1$，即旋转实际生成全群。在保持 $(V,W)$ 的上述操作下取 $(x,y)$ 字典序最小者。交换一对时其起始指数要换成另一端的指数。
* 同乘单位保持各 $k_p$、复消失频率总数及 $E,O$。因 $B(1)=7$，先用式 (2) 的 $p=7$ 普通界。再在 $\mathbb Q$ 上算 $\deg\gcd(A_*(Z),Z^m-1)=2q/N$。最后用整数结式计算 $E,O$，对其因子中已验证为素数且小于 $2^{62}$ 的 $p\ne3$ 检验式 (2)。忽略其余因子不会误删可行解。

仅 $q=14$ 留下四组。这个阶数初始有 1001 组，模七检验后有 29 组，消失频率总数检验后有 21 组。最后四组都满足
```math
               N=14,\quad V=W=3,\quad
            (x,y)\in\{(1,10),(5,20),(6,33),(15,24)\}.
```
恢复同乘单位的可能性，允许全局取共轭及交换两对。于是可设
```math
                    v=w=e^{j\pi\mathrm i/7},\quad
          r=b/a=v^k,\qquad j\in\{1,3,5\},\quad k\in\{3,5\}.        \tag{3}
```
这是因为 $y-x$ 是 9、15 或 27，后者模 42 等于 $-15$。检验时不再需要 $a$ 的绝对角度。

## 3. 六组角度的必要几何条件

沿用[四分之一转引理](quarter.md)的几何论证，给出修改之处。写
```math
 U=a(P+d)\cup b(P+e),\quad B_0=U\cup vU,\quad E_0=T\cap v^{-1}T,
 \qquad F=P-1,\quad z=1+d,\quad w_0=1+e.
```
$B_0$ 三重旋转对称，$U\subseteq E_0$。令 $\alpha$ 为 $v$ 的辐角到 $2\pi/3$ 的整数倍的最小距离，依 $j=1,3,5$ 是 $6,10,2$ 倍的 $\pi/42$。$E_0$ 的相邻边法线的角距交替为 $\alpha,2\pi/3-\alpha$。置
```math
 R_*=\frac1{2\cos(\pi/3-\alpha/2)},\qquad
 D_*=\max\left\{\sqrt3 R_*,\ R_*+\frac1{2\cos(\alpha/2)}\right\}.
```
则 $E_0$ 的模长和直径分别不超过 $R_*,D_*$。取 $R\ge R_*,D\ge D_*$ 如下表。再记 $\beta=\pi/3-\alpha$，表中 $A_0\le2\cos\beta,\ B_1\ge2\sin\beta$。

| $j$ | $A_0$ | $B_1$ | $R$ | $D$ |
|---|---:|---:|---:|---:|
|1|1.652|1.127|0.736|1.274|
|3|1.911|0.590|0.640|1.177|
|5|1.246|1.564|0.888|1.538|

每个 $p\in F$ 都满足
```math
 \Re p+\sqrt3|\Im p|\le0,\quad |p|\le D,\quad
 y_0=p+z,\quad y_1=p+w_0,\quad |y_i|\le R,\quad
                |y_0-gr y_1|\le D\quad(g\in\mu_3).              \tag{4}
```
这是因为 $0\in F$ 且 $ay_0,by_1\in E_0$。反之，若同时有
```math
\begin{split}
 \Re p+\sqrt3|\Im p|&<0,\\
 2\cos\beta(1+\Re p)-2\sin\beta|\Im p|&>1,\\
 \sqrt3(2+\Re p)-|\Im p|&>2D,
\end{split}                                                        \tag{5}
```
就有 $p\in\operatorname{int}F$。前两式保证 $1+p$ 在 $T$ 内部，而 $v^{\pm1}(1+p)$ 都不在 $T$，所以 $1+p\notin B_0$。第三式保证 $1+p$ 到另两个大顶点的距离都大于 $D$，故不在 $\omega P,\omega^2P$ 中。

对 $p\in F$ 及 $x=ay_0,by_1$，点 $x$ 不在 $U$ 中另一份的内部，$v^{\pm1}x$ 都不在 $U$ 内部。将相应点按各自所在候选位置逆变换回 $F$ 后即可用式 (5) 排除。对 $g=\omega,\omega^2$，若 $gx\notin U$，则必有
```math
 |x|<0.502,\qquad v^{2l}x\in U,\quad v^{2l+1}gx\in U
                          \quad\text{对每个整数 }l .              \tag{6}
```
事实上，与四分之一转引理相同，在一般点上 $J(y)=1_U(y)-1_U(gy)$ 满足 $J(vy)=-J(y)$。从 $J(x)=1$ 得到式 (6) 所列的全部点。又 $x$ 的十四个旋转像都在 $B_0$ 内，故整个四十二阶轨道在 $T$ 内。于是 $|x|\le1/(2\cos(\pi/42))<0.502$。用闭性推广到 $gx\notin U$ 的边界点。特别地，若 $|x|>0.502$，则 $gx\in U$，从而 $v^{\pm1}gx$ 也不在 $U$ 内部。

再用形心 $h$ 表示 $F$ 的一阶面积矩除以面积。由[四分之一转引理第 3 节](quarter.md)，
```math
 \Re h\le-1/\sqrt7,\qquad \Re h+\sqrt3|\Im h|\le0,\qquad
 (h+z)+r(h+w_0)=0,\qquad 3|1+h|^2+4|h+z|^2\le7/4 .
```
这里第三式是由 $B_0$ 形心为零并且 $1+v\ne0$ 得到。记 $K=1+r,\ L=z+rw_0,\ H=\bar K L$，有 $H=-|K|^2h$，于是
```math
 \Re H\ge 0.754\Re K,\quad \sqrt3|\Im H|\le\Re H,\quad
      12|K-L|^2+16|z-w_0|^2\le14\Re K.                           \tag{7}
```

## 4. 区间复核

程序 [paired_certificate.py](paired_certificate.py) 用有理数核验上表及 42 个旋转矩阵的误差。由马钦公式中两个反正切的交错级数各取 30 项，核验
```math
    p_0=3.14159265358979323846 <\pi<p_0+10^{-20}.
```
按 $[-\pi,\pi]$ 约化后以 $p_0$ 代入三角函数的 30 阶泰勒多项式，误差小于 $10^{-15}$。把坐标的绝对值减去这一误差，负值改为零，乘以 $S=10^7$ 再向下取整并恢复原符号。得到模长至多 $S$ 且欧氏误差小于 2 的整数向量。

程序 [paired_certificate.cpp](paired_certificate.cpp) 使用这些整数向量，全部坐标均以 $S$ 放大。这里是各误差界，数值均按放大后的单位计。

* 函数 visit 从四个中心坐标共同区间 $[-2^{24},2^{24}]$ 开始，逐层同时二分。若半宽为 $h_0$，每个复中心误差至多 $e_0=\lceil1.415 h_0\rceil$。先检查 $|z|,|w_0|$ 和式 (7)。$K,L,H$ 的误差分别至多 $2,2e_0+4,4e_0+20$。因为 $|K|,|L|\le2$ 在未放大坐标中成立，且每次复数乘积截断误差小于 2。这些界可直接对 $K,L$ 用三角不等式，计算 $H$ 时用近似 $K$ 模长仍不超过 $2S$。平方模长下界按各坐标绝对值减去误差再取非负部分计算。
* 函数 possible 对点 $p$ 和欧氏误差 $t$ 检查式 (4) 至 (6)。未舍入的角域线性式梯度模长至多 2，故每个式子只需留 $2t$ 的裕度。对 $\sqrt3$ 用 $1.732,1.733$ 的单侧界。对式 (5) 的第二式用 $A_0,B_1$ 的单侧界，若检验成功则必有 $1+\Re p>0$。第三式同理。每次乘以近似旋转参数，因真输入模长不超过 $S$，在已有误差外多留 4，包含坐标截断。因此式 (4) 的末式留 $2(t+e_0)+4$，一般旋转后反解回 $F$ 留 $t+2e_0+4$。对同一中心 $c$ 的反解 $q(p+c)-c$，也可用 $t+|q-1|e_0+4$，将 $|q-1|$ 取 2 与坐标绝对值和加旋转参数误差的较小值，乘积向上取整。
* 函数 run 以 17 个点为起点，除 0 外其余均预先用式 (5) 验证。检查 $gx\in U$ 时，只要两个反解点至少有一个仍可能在 $F$，程序就保留该分支。两者都排除时，才检查式 (6) 的全部必要点。对新的点同样递归，最多两层。
* 所有量均在有符号 64 位整数内。每个中心的坐标绝对值小于 $1.68S$，误差小于 $2.38S$。检查点至多连续反解三次，其模长和误差均小于 $16S$。两坐标的乘积及范数平方、式 (7) 的带系数平方和、误差乘积的绝对值均小于 $5000S^2<2^{63}$。

采用 C++17、Python 3.10 以上及 python-flint，保留断言，在本目录运行

~~~sh
python3 -B paired_certificate.py > /tmp/triangle-paired.txt
c++ -O3 -std=c++17 paired_certificate.cpp -o /tmp/triangle-paired
/tmp/triangle-paired < /tmp/triangle-paired.txt
~~~

复核中各组角度访问的最大二分深度如下，均小于程序允许的 11 层。

| $j$ | $k=3$ | $k=5$ |
|---|---:|---:|
|1|6|7|
|3|7|7|
|5|9|8|

所有参数盒均已排除，故式 (3) 无解，定理得证。
