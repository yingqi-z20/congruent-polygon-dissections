# 正三角形七等分

[一般朝向新稿](general/README.md)把无半转的无限旋转群限制为 3+2+2 型。三份互差 120°，另两对各由同一线性反射联系。位置定理另有角度条件。含半转等情形和一般几何排除仍开放。见[本次抽查](../VERIFICATION.md)。

> 研究稿，未经同行评审 · [结果导读](../RESULTS.md) · [复核范围](../VERIFICATION.md) · [在先工作](../PRIOR-ART.md)

先看[交接索引与完整复算命令](交接.md)。

本目录讨论把闭正三角形分成七个全等的有限多边形并。各份可以不连通，内部两两不交。以下均允许任意实平移。允许翻面且不限制朝向的一般问题尚未解决。

## 结论及阅读顺序

* [direct.md](direct.md) 汇总正三角形**不能保向七等分**的计算机辅助证明草稿。允许任意实转角和平移量，也允许每一份由许多互相分离的部分组成。与下一条合用可知，若有允许翻面的七等分，原型一定完全没有非平凡自等距。
* [symmetry.md](symmetry.md) 证明原型不能有任何非平凡旋转对称。这个结论不限制副本的朝向。
* [incidence.md](incidence.md) 给出任意有限朝向群必须满足的模七核维数下界，也适用于翻面。
* [power.md](power.md) 证明若各份由同一原型经平移和旋转得到，相对转角都是 $60^\circ$ 的整数倍，则七等分不可能。证明顺序为 [cyclic.md](cyclic.md)、[singular.md](singular.md)、[pole.md](pole.md)、[power.md](power.md)。
* [klein.md](klein.md) 处理同一条中线与其垂线生成的四元群。[任意份数的推广](../triangle_more/result/axes.md)还给出这类运动的完整分类。
* [d3.md](d3.md) 证明七份的相对运动不能全是大三角形自身的某种线性对称再平移。[mixed.md](mixed.md) 证明把三条中线反射改成与三条边平行的轴反射也不可能。两种情形均可混用六种朝向。
* [dihedral.md](dihedral.md) 给出含反射时的必要条件。若相对运动均保持正三角形三边的方向集合，则把朝向计数按对称合并后共有 579 类。该条件留下 101 类，再由上述纯旋转和两种六阶群结果去除六类，余下 95 类均生成十二阶群。[mixed.md](mixed.md) 对剩下的朝向类进行角点分型，用几何排除 343 型，再以局部点证书排除 2366 型（含沿边反射六阶子群的 20 型）。故**十二阶群下允许任意翻面也不可能**。
* [reflect3/rank.md](reflect3/rank.md) 讨论三重旋转及一条任意倾斜的反射轴生成的六阶群。可能的分割只能由绕中心旋转的三份和两对互为镜像的放置构成。[reflect3/tilt.md](reflect3/tilt.md) 给出轴的算术和投影约束。将镜像配对的反射轴规范为靠近原型顶角的方向后，[reflect3/near.md](reflect3/near.md)、[reflect3/sides.md](reflect3/sides.md)、[reflect3/wings.md](reflect3/wings.md) 分别排除 $(0,0),(0,1),(0,2)$ 三种朝向对。余下 $(1,1),(1,2),(2,2)$ 尚未排除。
* 对任意保向运动，[finite.md](finite.md) 给出角度和至少有一个消失频率，[actual.md](actual.md) 证明实际角度的和不能因等边三元组和两对相反数消失。[boundary.md](boundary.md) 进一步给出不依赖矩阵可逆性的边界矩方法，[shifted.md](shifted.md) 处理一组特殊朝向和平移。
* [projected.md](projected.md) 汇总前述保向结果和[另一组证明](../triangle_more/result/finite7/README.md)，把任意保向七等分归约至两个分支。[mixed-five.md](mixed-five.md) 为第二支提供高阶混合矩条件。
* 在第一支中，[centered-one.md](centered-one.md) 排除四个额外放置共用偏移量的情形，[paired-half.md](paired-half.md) 排除其中恰有一对为半转的情形，[quarter.md](quarter.md) 排除两对的相对旋转均为四分之一转的情形。[low.md](low.md) 用整数区间检验排除最外半径较小的情形。[peaks.md](peaks.md) 把较大半径时的两个角度比压缩成同一比值，[small-equal.md](small-equal.md) 及[一般同角比证明](../triangle_more/result/paired/peak-equal.md) 完成排除。
* [paired.md](paired.md) 和 [ratios.md](ratios.md) 给出部分低阶情形的补充检验，主定理不依赖这两个枚举结论。

## 有限计算复核

文中涉及有限计算的步骤均附程序。使用支持 C++17 和有符号 128 位整数的编译器、Python 3.10 以上，并保留断言。可通过环境变量 CXX 与 PYTHON 指定可执行程序。在本目录执行以下命令，使用 Python 标准库，依次复算 cyclic、singular、pole、power、dihedral、d3、quarter、finite 和 low。程序打印所创建的临时目录路径，其中保留各阶段输出。

~~~sh
sh verify.sh
~~~

其余检验先按[第七型的复核步骤](../triangle_more/result/finite7/README.md)检查源表和负号三元组分支，再用安装了 python-flint、python-sat、z3-solver 的 Python 执行以下命令。开发环境使用 Python 3.12、python-flint 0.9.0、python-sat 1.9.dev27 和 z3-solver 5.5.0。

~~~sh
python3 -B actual_certificate.py
python3 -B projected_certificate.py
python3 -B paired_certificate.py > /tmp/triangle-paired.txt
c++ -O3 -std=c++17 paired_certificate.cpp -o /tmp/triangle-paired
/tmp/triangle-paired < /tmp/triangle-paired.txt
python3 -B ratios_certificate.py > /tmp/triangle-ratios.txt
c++ -O3 -std=c++17 ratios_certificate.cpp -o /tmp/triangle-ratios
/tmp/triangle-ratios < /tmp/triangle-ratios.txt
python3 -B mixed_certificate.py
python3 -B reflect3/rank.py
~~~

其中反射轴偏转的归约程序还需要 NumPy。保向主定理还用到另一目录中的有限计算，各入口见 [direct.md 第四节](direct.md)。程序用于核验文中明确列出的有限步骤。整个证明仍需审阅数学论证。
