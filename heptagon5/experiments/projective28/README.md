# 28 阶的射影归一与四维上界

这个独立的 Lean 版本保留了[位移格、传递矩阵和 Fourier 分解](../../checkpoint/28阶证明.md)。它证明同样的 `Hepta.Layout.not_28`，把有限计算从 $117649$ 个输入减少到 $19608$ 个首项归一的代表，每个代表至多尝试两个尺度。主工程保留原来的 `Q28.checked`，两份证明可以分别复核。

## 缩放发生在特化以前

从非零加法泛函 $F:\Lambda\to\mathbf F_7$ 得到的六元组记作 $p$。它满足 $p\ne0$。若 $k\in\mathbf F_7^\times$，则 $kF$ 仍是非零、在七次旋转下不变、对相应反射为偶的泛函，而且
$$\operatorname{data}(kF)=k\operatorname{data}(F).$$
这是 [rescale 与 data_rescale](Hepta/Exclude28.lean)。取第一个非零坐标的逆元作为 $k$，可令首个非零坐标为 1。所需代表恰有
$$7^5+7^4+7^3+7^2+7+1=(7^6-1)/(7-1)=19608.$$

对每个代表 $p$，用 $B(p)$ 表示四步传递矩阵乘积之迹等于 2 的频率集合。由 [Checked28](Hepta/Checked28.lean) 的六个定理和 [Data.pick](Hepta/Interpret28.lean)，
$$|B(p)|\le2\quad\lor\quad |B(2p)|\le2.$$
这是六批 `decide +kernel`，该析取的两个分支都允许。若需要第二个分支，再把归一化后的泛函乘以 2。这里没有假设改变尺度后某个频率的迹或核维数保持不变。

于是存在一个泛函 $w$，其对应的特化矩阵 $M_w$ 满足
$$\dim\ker M_w\le2|B(\operatorname{data}(w))|\le4.$$
上界证明见 [Data.upper](Hepta/Waves28.lean) 和 [Residue.four](Hepta/Exclude28.lean)。秩给出的下界 `Residue.eight` 对每一个这样的 $w$ 都成立。把它应用于刚选出的同一个 $w$，得到 $8\le4$。从头到尾不需要在两个不同矩阵的上、下界间推理。

## 复核

在 `heptagon5/formal` 目录运行，最后一个参数请用一个尚不存在的目录。脚本只读主库。它给单独的搜索路径提供 `Hepta.Labels` 及其上游的 98 个模块，再从源文件构建本证明的 11 个模块。原有 `Hepta.Checked28` 的编译文件不在这个路径内。

~~~sh
LEAN_NUM_THREADS=1 lake build Hepta.Labels
d=$(mktemp -d)
LEAN_NUM_THREADS=1 lake env python3 ../experiments/projective28/check.py "$d/short"
~~~

本次[构建与重放日志](check.log)包含 Lean 版本、每项编译、[审计](Audit28.lean)及 `leanchecker -v` 的成功记录。六项计算声明 `checkedA` 至 `checkedF` 均无公理依赖，几何结论依赖 `propext`、`Classical.choice`、`Quot.sound`。附加检查只逐模块重放这 11 项，使用已导入的上游环境。

