# 五个投影方向共线时的四阶和五阶混合矩

> 研究稿，未经同行评审 · [结果导读](../RESULTS.md) · [复核范围](../VERIFICATION.md) · [在先工作](../PRIOR-ART.md)

本篇用[端点矩](boundary.md)直接给出保向七等分中所需的两个混合恒等式。平移矩阵可以恒等奇异。假设 $m=3q,\ q=2e>110,\ 3\nmid q$，角度 $\mu_m$ 中七个实际朝向为 $u_i$，奇异频率
```math
                  \{j\bmod m:A(j)=0\}=\{\ell,-\ell\},
        \qquad \ell\in\{e,-e\},\quad\ell\equiv1\bmod3.
```
记 $d_i=t_i/u_i,\ \omega=e^{2\pi\mathrm i/3},s=\omega^2$，前两项 $u_0=1,u_1=\omega,\ d_0=d_1=0$。本篇只讨论
```math
           (u_i^\ell)_i=(1,\omega,s,s,s,-s,-s).
```
令 $U$ 为模 $m$ 的单位中模 3 为 1 者，可以选用每个 $k\in U$ 的任意单射半线性映射 $f_k$，满足
```math
                  f_k(\alpha x)=\sigma_k(\alpha)f_k(x)
            \qquad \big(\alpha\in\mathbb Q(\zeta_m),\
                         \sigma_k(\zeta_m)=\zeta_m^k\big).
```
映射只需定义在全部有关点生成的有限维分圆域向量空间上。置 $v_{k,i}=f_k(d_i)$。下标列表 $I$ 允许重复，每个位置独立选映射，取子列表按位置计数。记
```math
 \Sigma I=\sum_{k\in I} k,\quad v_I=\prod_{k\in I} v_k,\qquad
 T_j(I)=\sum_{i=2}^6 p_i v_{I,i}\quad (|I|=j),
```
其中 $p_2=p_3=p_4=1,\ p_5=p_6=-1$，乘积逐坐标计算。假设全部所需映射下皆有 $T_1=T_2=0$。

对任意三个下标组成的列表 $J$，定义
```math
     H_J(v)=
     \frac{\sum_{i=2}^6 p_i u_i^{-\Sigma J} v_i}
          {\sum_{i=2}^6 p_i u_i^{-\Sigma J}-1}.
```
分母非零。事实上 $\Sigma J\equiv0\bmod3$ 且为奇数，不可能为 $0\bmod m$。因此 $\pm\ell-\Sigma J$ 都不奇异，并且 $A(\pm\ell-\Sigma J)$ 正是分母乘 $s^{\pm1}$，因为前两项之和是 $-s^{\pm1}$。

**定理。** 当 $t=4,5$，对任意 $t$ 个上述下标有
```math
        \Delta_t(I):=T_t(I)
              -\sum_{\substack{J\subset I\\|J|=3}}
                     T_3(J)\,H_J(v_{I\setminus J})=0 .           \tag{1}
```

## 1. 添加辅助下标

在 $t=4$ 时令 $b=\ell$，在 $t=5$ 时令 $b=-\ell$。令 $h\in\{1,2\}$ 由 $h\equiv b-t\bmod2$ 确定。取 $h$ 个添加的下标均为 $a\in U$，映射也相同。记添加后的列表为 $L$，令
```math
                         r=b-\Sigma L .
```
于是 $r$ 为偶数。用[边界矩引理第 1 节](boundary.md)式 (1)，将该文的 $k$ 换为 $-k$，使映射交织正的 $k$ 次幂。令 $V_J$ 为端点量沿 $J$ 各位置求导后在零处的值，$V^T_J$ 表示母图量。于是
```math
 A(\nu) V_J+
      \sum_{K\subsetneq J}\left(\sum_i u_i^\nu v_{J\setminus K,i}\right)V_K
                = V^T_J,\qquad
        \nu=b-\Sigma(L\setminus J).
                                                               \tag{2}
```
有 $V_\varnothing=0$。因 $\nu\equiv |J|-h\bmod3$，当 $|J|\not\equiv h\bmod3$ 时 $V^T_J=0$，而 $|J|=h$ 时 $V^T_J\ne0$。

若 $h=2,\ |J|=1$，需先证 $V_J=0$。当 $t=4$ 时，$L\setminus J$ 有五项，和为奇数，故 $\nu$ 的奇偶性不同于两个奇异频率。当 $t=5$ 时，$L\setminus J$ 有六项，$\nu\equiv b\bmod3$。只要这六个下标的和不为 $0\bmod m$，就不会奇异。第 3 节说明如何在归纳全过程中保证这一点。因此 $V_J=0$。由式 (2)，任取 $|J|=h$ 均有
```math
                                V_J\ne0 .                        \tag{3}
```

当 $K$ 为 $L$ 的三元子列表时，取 $J=L\setminus K$，于是 $\nu=b-\Sigma K$ 不奇异，且母图量为零。式 (2) 化为
```math
           V_{L\setminus K}
                =-\sum_{\substack{D\subsetneq L\setminus K\\ |D|\ge h}}
                       H_K(v_{L\setminus(K\cup D)}) V_D .         \tag{4}
```
这是因为 $v_{J\setminus D}$ 的前两坐标均为零。

## 2. 消去低阶量

在式 (2) 取 $J=L$，因 $A(b)=0$，除以 $s$ 或 $s^{-1}$，由 $T_1=T_2=0$ 得
```math
 0=\sum_{\substack{D\subset L\\ h\le |D|\le t+h-3}}
                       T_{t+h-|D|}(L\setminus D) V_D .
```
对上界 $|D|=t+h-3$ 的项代入式 (4)。当 $t=4$ 时，只剩 $|D|=h$ 的项。当 $t=5$ 时，还出现 $|D|=h+1$ 的项，它的系数恰为 $\Delta_4(L\setminus D)$，已由四阶结论消去。故依次得到
```math
                 \sum_{\substack{D\subset L\\|D|=h}}
                         \Delta_t(L\setminus D)V_D=0 .           \tag{5}
```
这一步没有求解 $t=5$ 时可能恰落在另一个奇异频率上的 $h+1$ 阶端点量。

固定辅助下标 $a$ 及其映射，在目标列表 $I$ 中任选若干位置换成该辅助项，得到 $I'$。按 $I'$ 中保留原位置的个数归纳证明 $\Delta_t(I')=0$。在式 (5) 对 $I'$ 加 $h$ 个辅助项。凡 $D$ 中有保留原位置者，系数已由归纳假设消去。其他项中 $D$ 的位置全为辅助项，故各项均为 $\Delta_t(I')$ 乘同一非零数，见式 (3)。于是得到所求结论，包括全部位置换过的起始情形。先完成 $t=4$ 对所有列表的归纳，再进行 $t=5$。

## 3. 选择辅助项

仅在 $t=5,h=2$ 时需要附加条件。对五个给定下标的每个子列表 $J$，避开
```math
                   (6-|J|)a=-\Sigma J\pmod m .
```
这足以覆盖归纳中任何六个位置。因 $\#U=\varphi(q)$，可在模 $q$ 的单位中选 $a$，再指定 $a\equiv1\bmod3$。以下按 $|J|$ 计数禁用的模 $q$ 剩余类。

* 零项无解，因为 $q>110$。一项的每个方程至多有一解，因为若 $5\mid q$ 则右侧是单位而无解。三项的每个方程至多有一解，因为 $3\nmid q$。五项至多禁用一值。这三类共至多 $5+10+1=16$ 值。
* 若 $4\nmid q$，两项和四项共至多禁用 $2\cdot10+2\cdot5=30$ 值。
* 若 $4\mid q$，两项有解必须这两个下标模 4 相反，每对至多四解。若五项中两个奇剩余类的个数不是 $2,3$，这样的对数至多四，连同四项的至多十解也只禁用 26 值。若个数为 $2,3$，这样的对数为六。四项有解必须四数之和为 $2\bmod4$，故两个奇剩余类各取奇数次。只能是从原来的五项中删去二项组中的一项。于是两类共至多禁用 $4\cdot6+2\cdot2=28$ 值。

综上至多排除 46 值。又 $\varphi(q)\ge48$。若小于 48，因 $3\nmid q$，则 $q$ 不可能有三个不同奇素因子，故
```math
                     q\le2\cdot\frac54\cdot\frac76\varphi(q)<140.
```
而 $112,116,118,122,124,128,130,134,136$ 的欧拉函数值依次为 $48,56,58,60,60,64,48,66,64$。因而总能选到所需辅助项。证毕。
