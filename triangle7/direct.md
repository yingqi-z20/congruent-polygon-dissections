# 正三角形不能作保向七等分

> 研究稿，未经同行评审 · [结果导读](../RESULTS.md) · [复核范围](../VERIFICATION.md) · [在先工作](../PRIOR-ART.md)

**定理。** 设 $P$ 是有限个有内部的闭多边形的并，可不连通。不存在七个保向等距运动，把 $P$ 的七个像内部两两不交地拼成正三角形。平移量、转角、分量数以及边和顶点数均没有预设限制。

这是由本目录与[另一组证明](../triangle_more/result/)合并得到的计算机辅助证明草稿。以下把各分支接在一起，并标出所用的有限计算。允许翻面后能否七等分，还需另外研究。

## 一、从任意七次放置得到两个分支

反设有这样的七次放置。把母图中心取为原点，记 $\omega=e^{2\pi i/3}$，写 $s=\omega^2$。由[对称伙伴定理](../triangle_more/result/partners.md)，改选原型并选定顶点后，七份中有 $P,\omega P$，且 $P$ 含一个大顶点。对相对转角生成的群，先由[半转命题](../triangle_more/result/odd7.md)得到 $-1$ 在群中，再由[无限阶排除](../triangle_more/result/infinite7.md)得该群有限。故它是某个 $\mu_m$，其中 $6\mid m$。[六方向定理](power.md)排除 $m=6$。

将运动写成 $x\mapsto u_i(x+d_i)$，$i=0,\ldots,6$，其中 $u_i\in\mu_m,\ d_i\in\mathbb C$。前两项对应 $(u_0,d_0)=(1,0),\ (u_1,d_1)=(\omega,0)$。由[消失和定理](finite.md)，至少有一个整数 $j$ 使 $A(j)=\sum_i u_i^j=0$。由[投影分类定理](projected.md)，实际放置必满足下列两种模式之一。

* 七份包括 $P,\omega P,sP$。另四份是
  ```math
            a(P+d),\quad av(P+d),\quad b(P+e),\quad bw(P+e).
  ```
  有共同整数 $\ell\equiv1\bmod3$ 使 $v^\ell=w^\ell=-1$。因而每个比值的阶都为偶数且与 3 互素。
* 令 $m=3q$，则 $q=2f\ge64,\ 3\nmid q$，并且模 $m$ 的所有消失频率恰为 $f,-f$。

这里的归约同时处理了平移矩阵的形式行列式恒零与不恒零两类。恒零情形的桥梁是[边界矩](boundary.md)、[移位矩阵](shifted.md)和[实际三元组排除](actual.md)。不恒零情形及其中用到的分型见[角度工具](../triangle_more/result/finite-tools.md)、[初步分类](../triangle_more/result/finite-classes.md)、[三项与四项](../triangle_more/result/finite34.md)和[低于 192 阶的有限角检验](../triangle_more/result/finite7/README.md)。

## 二、两个分支分别都不可能

第二种模式恰好满足[大阶角度排除定理](../triangle_more/result/angular/README.md)的假设。其群阶有限化用[群阶上界](../triangle_more/result/limit7/README.md)、[混合矩降维](../triangle_more/result/reduce7.md)和[无逆矩阵时的四、五阶矩](mixed-five.md)。该定理已涵盖形式行列式恒零的情况，故第二种模式排除。

对第一种模式，取大三角形外接圆半径为单位，选所指定的大顶点为 1。若 $d=e$，用[单一偏移量定理](centered-one.md)。若两对均为半转对，用[六重对称面积定理](../triangle_more/result/sixfold.md)。若恰一对为半转对，用[单半转对定理](paired-half.md)。

因此可设 $d\ne e$，而 $v,w$ 均非半转。记四个放置之并为 $B$。它是从母图中扣去前三份后所得余部的闭包，因而关于原点有三重旋转对称。令 $M=\max_{x\in B}|x|$。

* 若 $M\le1/\sqrt3$，把所有长度乘以 $\sqrt3$，正好得到[内层定理](low.md)排除的情形。该定理对四个旋转的角度不要求有理性。
* 若 $M>1/\sqrt3$，由[最外层定理](peaks.md)，两个比值相同或互逆。可在一对内交换顺序，使二者同为 $v$。设其阶数为 $N$。若 $N=4$，用[四分之一转定理](quarter.md)。若 $N$ 为 8、10、14，用[小阶同角比的外层排除](small-equal.md)。若 $N\ge16$，用[一般同角比的外层排除](../triangle_more/result/paired/peak-equal.md)。这已经覆盖所有不小于 4 且不被 3 整除的偶数。

两种模式都已排除，定理得证。上述推理不需要[低阶枚举的补充检验](paired.md)或[按旋转比枚举的补充检验](ratios.md)的枚举结论。

## 三、允许翻面时的推论

如果正三角形存在允许翻面的七等分，原型必没有任何非平凡的平面等距对称。事实上，非平凡旋转已由[旋转对称性障碍](symmetry.md)排除。若有任何反向自等距，在每个反向放置之前先作这一自等距，即把全体放置变为保向而保持各份点集不变，与本定理矛盾。非零平移当然不可能保持有界非空集合。

因而从给定原型到任一份的等距运动是唯一的。两种手性必须同时出现，交换原型的手性后，其份数只能为 $6+1,5+2,4+3$。这是允许翻面问题的必要条件。

## 四、复核位置

除每篇列出的几何、代数论证外，有限检验分布在以下各处。

|项目|复核入口|
|---|---|
|六方向、有限角消失和、四分之一转、内层参数盒|本目录 [verify.sh](verify.sh)|
|实际三元组、无逆矩阵时的低阶候选|本目录 [actual_certificate.py](actual_certificate.py)、[projected_certificate.py](projected_certificate.py)|
|无限阶末端计算|[无限阶篇](../triangle_more/result/infinite7.md)和 [terminal.py](../triangle_more/result/terminal.py)|
|低于 192 阶的有限角分型|[有限角分型复核](../triangle_more/result/finite7/README.md)|
|群阶上界|[上界的算术检验](../triangle_more/result/limit7/README.md)|
|较大有限角阶数|[大阶角度复核](../triangle_more/result/angular/README.md)|

须保留所有断言。有限检验只核对相应的枚举、代数计算或参数盒排除，不能替代对前提和推理本身的审阅。
