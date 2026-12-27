# 第三朝向下的强制线段

> 研究稿，未经同行评审 · [结果导读](../../RESULTS.md) · [复核范围](../../VERIFICATION.md) · [在先工作](../../PRIOR-ART.md)

沿用 [最高支撑线篇](sides.md) 全部记号。为方便引用，重述这里的参数关系
```math
 V=1+\kappa+\kappa^2,\quad l=\frac{1+2\kappa}{V},\quad
 r=\frac{1-\kappa^2}{V},\quad s=l-r,\quad
 a=\frac{1-\kappa}{3},\quad b=\frac{1+2\kappa}{3(1+\kappa)},\quad
 c=1-a-b=a+\kappa b.
```
其中 $0<\kappa<1,\ \tau=l a=r b,\ A_0=l-\tau,\ A_1=r-\tau$，且
$0<a<1/3<c<b<1/2$。$F=\{x\in T:x_1/a+x_2/b\le1\}$。

## 1. 第三朝向的二选一

设 $j=2$，即放置 $E=\omega^2(P+e)$。有以下两个分支。

* **甲。** 有 $h_e\ge b$，于是 $F\subseteq P,\ h\le1-b$，且 $e_2\ge c>1/3$。
* **乙。** 令
  ```math
       w=\frac{e_2+\kappa h_e}{1+\kappa},\qquad m=b-w .
  ```
  则
  ```math
  \begin{gathered}
       0<w<b,\quad h\le m<b,\qquad e_2\le b/2,\quad h_e\le 1/3,\\
       (m,1-m,0)\in P,\qquad h\le b(1-w/c),\\
       v_1+t\le m,\qquad (Sv)_1\ge r w\quad(v=d,e),\\
       s>r .
  \end{gathered}                                                  \tag{1}
  ```

证明取反射轴函数 $\phi(x)=x_1-\kappa x_2-a$。在 $\omega^2(1+e)$ 处它等于 $(1+\kappa)(h_e-b)-e_1$。若非负，便是甲，因为 $h\ge h_e\ge b$ 保证 $F\subseteq P$，从而 $W=(1-b,0,b)\in P$，给出 $h\le1-b$。又 $e_2\ge a+\kappa(1-h_e)\ge c$。

若它为负，则 $\phi$ 在 $\omega^2(F\cap\{x_1,x_2\le h\}+e)$ 上均非正，因括号内的强制区域有连通内部，若跨过反射轴则与镜像内部相交。考虑其中 $(1-y,0,y)$ 经位移和旋转后的像，轴函数为
```math
                (1+\kappa)(y+w-b).
```
于是 $\min(h,b)\le m=b-w<b$，且 $h_e\le h\le m$。由于 $w\ge e_2,\ w\ge\kappa h_e/(1+\kappa)$，可得 $e_2\le b/2,\ h_e\le1/3$。

还可利用整条反射轴的一段。对满足
```math
          x_1=q,\quad x_2=m-\frac{\kappa q}{1+\kappa},
                         \qquad 0<q<a w/c
```
的点 $x$，有 $\phi(\omega^2(x+e))=0$，且 $x$ 在 $F$ 内部。的确，$x_1/a+x_2/b<1$ 等价于 $q<a w/c$，用到 $b-\kappa a/(1+\kappa)=c$。另有 $x_2>0$，因为 $w=b-m\le b-a<c$ 给出 $q<a$，且 $m\ge h\ge a$。若 $x$ 是 $P$ 内点，则 $E,SE$ 在其变换像附近内部重叠。又 $x$ 不在 $B$ 或 $\omega P$ 中，因 $x\in F^\circ,\ x_1<h$。由这两份的闭性和母图覆盖，$x$ 必在 $\omega^2P$ 中。于是
```math
      \bigg(m-\frac{\kappa q}{1+\kappa},\
          1-m-\frac{q}{1+\kappa},\ q\bigg)=\omega x\in P .
```
由闭性，两端点也在 $P$ 中。取最大 $q$ 得 $h\le b(1-w/c)$，取 $q=0$ 则 $(m,1-m,0)\in P$。把此点平移 $v$ 后及再反射后均在 $B$，第一个点的第 1 坐标至多为 $1-t$，第二个点的第 1 坐标至少为零，故
```math
              v_1+t\le m,\qquad (Sv)_1\ge r w .
```
特别地，$-r e_1+s e_2\ge r w\ge r e_2$。若 $s\le r$，则必 $e_1=0$，这使 $S(1+e)\in T$ 要求 $e_2\ge b$，矛盾。证明完毕。

## 2. 朝向 $(i,j)=(0,2)$ 时的一半符号

设 $(i,j)=(0,2)$。由[最高支撑线篇第 5 节](sides.md)，$D$ 必在第一侧，故 $d_2\ge l t>t$。记 $\Delta=d-e,\ \Delta'=S\Delta$。由[轴投影命题](tilt.md)第 2 节，
```math
       \big(-(1+s)\Delta_1-(1+l)\Delta_2\big)
       \big((1+l)\Delta_1+r\Delta_2\big)\ge0.
```
于是 $\Delta_1,\Delta_2$ 异号，且
```math
                 \frac{1+s}{1+l}
             \le -\frac{\Delta_2}{\Delta_1}\le\frac{1+l}{r}.
```
因为 $(1+s)/(1+l)>s/l$，有 $\Delta'_0=-s\Delta_1-l\Delta_2$ 与 $\Delta_1$ 同号，$\Delta'_1=-r\Delta_1+s\Delta_2$ 与 $\Delta_1$ 异号。

**命题。** 必有 $d_1<e_1,\ d_2>e_2$，且 $E$ 只能在第 1 节的乙分支。

反设 $\Delta_1>0$。对任意 $x\in B,\ x_0=H$，写 $y=Sx$。用 [最高支撑线篇第 2 节的表](sides.md) 检查三个支撑方向。

* 取 $k=0$。$D,SD$ 在第 0 坐标都达不到 $H$，因为 $d_2\ge l t$，见最高支撑线篇第 3 节。$E$ 被 $\Delta_1>0$ 排除。故只能由 $SE$ 覆盖，且 $y_1\ge e_2,\ \Delta'_2\le0$。
* 还有 $\Delta'_2<0$。否则对第 0 坐标等于 $H$ 的所有 $x\in B$，把覆盖它的 $SE$ 中的 $e$ 换成 $d$，所得的 $x+S\omega^2\Delta$ 仍在 $B$，且第 0 坐标仍等于 $H$。非空有界集不可能在非零平移下映入自身。
* 于是 $-\Delta_2>(l/r)\Delta_1>\Delta_1$，故 $\Delta_0>0$。取 $k=2$，$D,SD,E$ 分别由 $\Delta_2<0,\ \Delta'_2<0,\ \Delta_0>0$ 排除，只能由 $SE$ 覆盖，给 $y_2\ge e_1$。

总之，由 $x=S y$，
```math
          t=1-A_0+s y_1+l y_2\ge1-A_0+s e_2+l e_1.              \tag{2}
```
若为甲，$e_2>1/3$，故 $h>1/3$。原点论证给 $-d\in P$，从而 $d_2\le1/3$。另一方面 (2) 给出 $l t\ge l(1-A_0+s b)>1/3$，因为
```math
 l(1-A_0+s b)-1/3
       =\frac{\kappa^2(1+6\kappa+3\kappa^2-\kappa^3)}
                   {3(1+\kappa)V^2}>0 .
```
与 $d_2\ge l t$ 矛盾。

若为乙，则 $b/2\ge e_2>d_2\ge l t$。由 (2) 得 $(1-ls)t>1-A_0$。然而 $1-ls=r^2$，且
```math
       \frac{2l(1-A_0)}{r^2}-b
             =\frac{(1-\kappa)(1+2\kappa)}{3(1+\kappa)^2}>0 .
```
仍然矛盾。故 $\Delta_1<0,\ \Delta_2>0$。此时若为甲，则 $d_2>e_2>1/3$，原点无法由任何一份覆盖，故只能为乙。

## 3. 最小支撑线排除最后的符号

令 $\lambda=\min_{x\in B}x_0$，由三重对称性，三个坐标的最小值全相同。下述两个严格不等式只需要第 1 节的乙分支，不需要 $(i,j)=(0,2)$。对 $v=d,e$，
```math
                        \lambda<v_1,\qquad \lambda<v_2 .          \tag{3}
```
事实上，$S(1+v)\in B$，而 $(m,1-m,0)=p\in P$ 给 $S(p+v)\in B$。由 $h_v\le h<b,\ l-1<r$ 及 (1)，
```math
\begin{aligned}
 \lambda&\le (S(1+v))_2
             =v_1+(l-1)v_1+r v_2-\tau<v_1,\\
 \lambda&\le (S(p+v))_1
             =-r w-r v_1+s v_2<v_2 .
\end{aligned}
```
第一行使用 $r b=\tau$，第二行使用 $w>0$。

现在仍设 $(i,j)=(0,2)$，由第 2 节可设 $\Delta_1<0,\Delta_2>0$，故 $\Delta'_0<0,\Delta'_1>0$。取 $x\in B$ 满足 $x_1=\lambda$。

* 由 (3)，不可能 $x\in D$ 或 $x\in E$，因为两份的第 1 坐标分别至少为 $d_1,e_2$。
* 若 $x\in SD$，把位移 $d$ 换成 $e$，所得 $x-S\Delta$ 也在 $B$。它的第 1 坐标为 $\lambda-\Delta'_1<\lambda$，矛盾。
* 若 $x\in SE$，把位移 $e$ 换成 $d$，所得 $x+S\omega^2\Delta$ 也在 $B$。它的第 1 坐标为 $\lambda+\Delta'_0<\lambda$，矛盾。

因此 **朝向 $(0,2)$ 已全部排除**。归约中可把后四份整体转动以使指定镜像配对的反射轴成为三条轴中靠近顶角 $1$ 的一条，再取共轭以使 $0<\theta<60^\circ$。结合 [near.md](near.md) 及 [sides.md](sides.md)，六种无序朝向对中只剩 $(1,1),(1,2),(2,2)$。
