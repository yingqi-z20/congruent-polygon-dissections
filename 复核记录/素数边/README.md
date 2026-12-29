# 正素数边形五等分的复核记录

[研究索引](../../five/prime/README.md) · [旋转伙伴的独立复算](../旋转伙伴/README.md) · [保向非等差](../../five/prime/direct/README.md)

本目录的结果只用于各自的引理。所有文件都是由程序输出的计数，阅读证明时还须核实从几何条件到程序输入的归约。

## 1. 两个编译环境的对照

* [双端检验](双端检验.txt)从 45 到 999。Mac 上的 Clang 运行和 Linux 上的 GCC 加未定义行为检查运行逐字节一致。共 318 行及 1,740,189 个三元组，最终每行的 open 均为零。over 记局部查询达到递归上限的次数。这类查询一律保留可能性，不能用来降低上界。
* [半周内](半周内.txt)的两台机器也给出相同统计。[分区和边界说明](../../five/prime/direct/半周内.md)给出每段所用约束。front 与 cone 分别处理 $D>h/40$ 和 $0<D\le h/40$，均要求最终未决数为零。
* [筛法](筛法.log)为[素因子数下界](../../five/prime/direct/素因子数.md)的有限常数计算，用整数控制舍入。

从项目根目录运行下列命令。输出重定向到临时文件，再与记录比较。

~~~sh
python3 -B five/prime/direct/run.py --jobs 5 --last 999 --san > /tmp/p-direct.txt &&
  cmp /tmp/p-direct.txt 复核记录/素数边/双端检验.txt
for name in front cone
do
  c++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all \
      "five/prime/direct/$name.cpp" -o "/tmp/p-$name" &&
      "/tmp/p-$name" || exit 1
done > /tmp/p-front.txt
cmp /tmp/p-front.txt 复核记录/素数边/半周内.txt
python3 -B five/prime/direct/sieve.py > /tmp/p-product.txt &&
  cmp /tmp/p-product.txt 复核记录/素数边/筛法.log
~~~

## 2. 剪开的一致性检查

[check_lift.cpp](../../five/prime/direct/check_lift.cpp)从 $P_0=1$ 开始，只扩充已经被要求占用的行，完成后把剩余可选列全部置零。这会漏掉多个独立分支任意叠合的情况。这里只取例检验公式，没有以算例代替证明。

1. 取 $h\le300,\ 7A\le h,\ W<h-F$。共得到 14,544 组非空解，核对[大空隙](../../five/prime/direct/大空隙.md)的计数。其中 12,986 组满足 $11A\le h$，另核对逐个剩余类的恒等式和中间占用。
2. 取 $h\le165,\ 7A>h,\ W<h-\max(F,2A)$，另得 45 组。加入这批是为了核对较短中间区间、甚至没有中间区间的情形。
3. 取 $h\le450,\ 15A\le h,\ 2W\le h+3(A+D)$。共得到 7,178,509 组解，核对[双跨越](../../five/prime/direct/双跨越.md)中的路径计数、分叉与非分叉集的多项式恒等式。若 $C\ge7A+D$，另核对中间列的周期和零项数。第 1 方向有 440 组发生跨越。第 0 方向未在这一批算例中出现，不能据此忽略该方向。

三批的 midpoint 一列计数所有无跨越的解。逐项核对方差、中点平均值及模 $D$ 的每类计数。若 $h\le300$，再恢复三个方向的全部路径，验证两种移位交换、每个六边形闭合，以及该解与其负标号镜像组成的行列式可先后整除 $1-X^{2A},1-X^D$。hex 是这部分的总数，determinant 是行列式不恒为零的样本数。[中点一文](../../five/prime/direct/中点.md)还有关于不同解的推论，证明不依赖试验。

三批逐项回代覆盖等式，计算所有系数之差，要求恒等于零。[原始计数](剪开.txt)来自下列命令。Mac 上的 Clang 和 Linux 上的 GCC 两次输出一致，包括末行的半周期检查。

~~~sh
c++ -std=c++17 -O3 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all \
    five/prime/direct/check_lift.cpp -o /tmp/p-lift &&
  /tmp/p-lift > /tmp/p-lift.txt &&
  cmp /tmp/p-lift.txt 复核记录/素数边/剪开.txt
~~~

一个检查假设的反例是 $h=45,A=4,B=23$，此时 $D=3,C=15$。取 $P=\{0,15,30\},M=P+B$ 即为无分叉解，且 $11A\le h,\ 2W\le h+3(A+D)$。因此单用这组较宽的区间条件不能推出有分叉。真实几何分支另有排除三阶差的条件，此算例不构成几何反例。

## 3. 保向非等差的剩余角度

[百分之一周](../../five/prime/direct/百分之一周.md) 用 small 检验最短角不足八个母图步长、且 $A<512$ 时的整数支撑线条件。Clang 和 GCC 加未定义行为检查均与[半周外记录](半周外.txt)一致。

~~~sh
c++ -std=c++17 -O3 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all \
    five/prime/direct/small.cpp -o /tmp/p-small &&
  /tmp/p-small > /tmp/p-small.txt &&
  cmp /tmp/p-small.txt 复核记录/素数边/半周外.txt
~~~

[半周期](../../five/prime/direct/半周期.md)另有[算例检查](../../five/prime/direct/flow_check.hpp)。程序只对已有整数提升且 $h\le300$ 的 27,663 个样本作低次形式级数延拓，逐项核对延拓重合范围、取补及差分关系，另检验 2,075,615 次半周期计数界。1,769 个样本的 $k>0$，其中 1,195 个在程序选定步长后各处往返次数平衡，531 个符合命题的区间条件。这 531 个中有 495 个的实际重合区间短于 $2A$。数字均见[剪开记录](剪开.txt)最后一行。

## 4. 全角域检验

[最终程序](../../five/prime/direct/whole.cpp)使用[全角域文稿](../../five/prime/direct/全角域.md)中的参数。早期试验曾把相差半圈的两个零行位置和两种几何角的对应次序互换。该试验作废。修正后加入[连续角标](../../five/prime/direct/连续角标.md)、共边计数与两种周长上的位移，标准结果见[全角域](全角域.txt)。Clang 与 GCC 均开启未定义行为检查，GCC 另开标准库断言，输出一致。

~~~sh
c++ -std=c++17 -O3 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all \
    -D_GLIBCXX_ASSERTIONS five/prime/direct/whole.cpp -o /tmp/p-whole &&
  /tmp/p-whole > /tmp/p-whole.txt &&
  cmp /tmp/p-whole.txt 复核记录/素数边/全角域.txt
~~~

second pass 是需要第二轮的区域数。long interval 是[连续角标](../../five/prime/direct/连续角标.md)的使用次数。flow tests 是进入共边位移检验的次数，sign、half 和 means 分别对应位移方向、集中在半个周期内和中点平均值的矛盾。joint tests 为两端同时满足剪开条件的检验次数。exclusions 的八个数按全角域第 2 节排列。orders 和 branches 是联合次序查询和分支数，order limits 为这种查询到达上限的次数。局部覆盖搜索也有单独的节点预算，各种超限一律保留可能。最后 open 为零才算覆盖完成。

另有[细分参数结果](全角域细分.txt)。初次用第二轮预算 12,000 时，七个区域未能排除。固定同一网格，将第二轮预算调到 50,000，从头运行后全部排除。用以下命令可复现后一项。两套分区共享归约和逻辑程序，不能视为独立证明。

~~~sh
sed -e 's/steps = 8/steps = 10/' \
    -e 's/r = 8, budget = 2500, depth = 9, prec = 1024/r = 9, budget = 3500, depth = 10, prec = 1536/' \
    -e 's/depth == 9/depth == 10/' \
    -e 's/depth = 11/depth = 12/' \
    -e 's/prec = 2048/prec = 3072/' \
    -e 's/r = 10;/r = 11;/' \
    -e 's/budget = 8000/budget = 50000/' \
    five/prime/direct/whole.cpp > /tmp/p-fine.cpp
c++ -std=c++17 -O3 -Wall -Wextra -Ifive/prime/direct /tmp/p-fine.cpp -o /tmp/p-fine &&
  /tmp/p-fine > /tmp/p-fine.txt &&
  cmp /tmp/p-fine.txt 复核记录/素数边/全角域细分.txt
~~~

## 5. 三阶分组的临界方向

[八点规则](../../five/prime/三阶短路.md)的[代数核验](三阶短路.txt)检查了复合变换和位移公式、三角函数界以及各个常数。[临界邻域的排除](../../five/prime/三阶临界.md)另用了三份[内外清单](../../five/prime/critical3.txt)。[有理数核验](三阶临界.txt)对每份清单枚举各结点的 36 种状态，检查归一化之前的点积。一般位置检查严格间距，重合位置检查位移恒等式或方向导数。几何推导和误差估计见正文。

~~~sh
python3 -B five/prime/check_turn.py > /tmp/p-turn.txt &&
  cmp /tmp/p-turn.txt 复核记录/素数边/三阶短路.txt
python3 -B five/prime/check_critical.py > /tmp/p-critical.txt &&
  cmp /tmp/p-critical.txt 复核记录/素数边/三阶临界.txt
~~~

## 6. 混合角度赋值的空隙

[四分之一周界](../../five/prime/mixed/四分之一周.md)使用闭路的周期维数和小范围填充。默认查询超过 16 个结点即保留可能。三个输出分别对应 [Python 默认参数](混合空隙.txt)、[加密参数](混合空隙细分.txt)和 [C++ 的不同实现](混合空隙交叉.txt)。命令在项目根目录执行。

~~~sh
python3 -B five/prime/mixed/gap.py > /tmp/p-mgap.txt &&
  cmp /tmp/p-mgap.txt 复核记录/素数边/混合空隙.txt
python3 -B -c 'from five.prime.mixed.gap import run; run(128,3,3,120)' > /tmp/p-mgap2.txt &&
  cmp /tmp/p-mgap2.txt 复核记录/素数边/混合空隙细分.txt
c++ -std=c++17 -O3 -Wall -Wextra -Werror -fsanitize=undefined -fno-sanitize-recover=all \
    five/prime/mixed/alternate.cpp -o /tmp/p-mgap &&
  /tmp/p-mgap > /tmp/p-mgap3.txt && cmp /tmp/p-mgap3.txt 复核记录/素数边/混合空隙交叉.txt
~~~

[双消失定理](../../five/prime/mixed/双消失.md)沿用前面的周期秩结论，另作最左点检验。[默认](混合竖直.txt)和[细分](混合竖直细分.txt)以区间中点取样，[另一实现](混合竖直交叉.txt)用分子分母分别相加得到的内点。Python 需 3.10 或更新版本。

~~~sh
python3 -B five/prime/mixed/vertical.py > /tmp/p-mv.txt &&
  cmp /tmp/p-mv.txt 复核记录/素数边/混合竖直.txt
python3 -B -c 'from five.prime.mixed.vertical import run; run(128,3,3,120,4)' > /tmp/p-mv2.txt &&
  cmp /tmp/p-mv2.txt 复核记录/素数边/混合竖直细分.txt
c++ -std=c++17 -O3 -Wall -Wextra -Werror -fsanitize=undefined -fno-sanitize-recover=all \
    five/prime/mixed/vertical.cpp -o /tmp/p-mv &&
  /tmp/p-mv > /tmp/p-mv3.txt && cmp /tmp/p-mv3.txt 复核记录/素数边/混合竖直交叉.txt
~~~

## 7. 等差角相对阶上界

[证明稿](../../five/prime/ap/README.md#5-相对阶的一致上界)中的[局部离散核对](等差角路径.txt)检查两步与三步展开、平移的符号及旋转幂次。半轴递推还抽查了一百种间隔。这个有限抽查没有代替正文的全称论证。

~~~sh
python3 -B five/prime/ap/check_limit.py > /tmp/p-ap-limits.txt &&
  cmp /tmp/p-ap-limits.txt 复核记录/素数边/等差角路径.txt
~~~

## 8. 混合分支的两个小角

[小角排除稿](../../five/prime/mixed/小角排除.md)的[离散核对](混合小角.txt)含两次消元、四种递推、四分之一周处的系数、两步和三步的指标式及六种转角。半轴方程另以不同次序枚举 228,907 组有理参数，留下八种比例。所有实参数的分类依靠[半轴递推的证明](../../five/prime/mixed/半轴递推.md)。有限检验没有涉及弱极限和母图的边界逼近。

~~~sh
python3 -B five/prime/mixed/check_small.py > /tmp/p-mixed-small.txt &&
  cmp /tmp/p-mixed-small.txt 复核记录/素数边/混合小角.txt
~~~

## 9. 混合分支的位移与单角极限

[绝对平移下界](../../five/prime/mixed/平移下界.md)的[常数检查](混合平移.txt)用有理数和反正切交错级数验证角度、半径和窄环面积的比较。[单角极限](../../five/prime/mixed/单角极限.md)至[直角界](../../five/prime/mixed/单角直角.md)的[离散检查](混合单角.txt)从标号恢复两行的局部选择，核对角度极小点和例外表中的整数样例，并用多项式插值核对四条恒等式。有限样例没有代替角度区间和薄层极限的论证。

~~~sh
python3 -B five/prime/mixed/check_radius.py > /tmp/p-radius.txt &&
  cmp /tmp/p-radius.txt 复核记录/素数边/混合平移.txt
python3 -B five/prime/mixed/check_single.py > /tmp/p-single.txt &&
  cmp /tmp/p-single.txt 复核记录/素数边/混合单角.txt
~~~

[相对平移无界的角度下界](../../five/prime/mixed/单角大平移.md)的[六次有理数分区](混合大平移.txt)是证明的一部分。程序需要 Python 3.10 及以上。两种符号下每种检查 2,506 个主分区代表，另枚举落在整周的角度从哪一侧趋近，所有分界和交点均保留。格点半径为二至四，均未触发搜索预算。剩余的直角条件由解析递推排除，端点 $5/14$ 周不包含在排除范围内。

~~~sh
python3 -B five/prime/mixed/check_large.py > /tmp/p-large.txt &&
  cmp /tmp/p-large.txt 复核记录/素数边/混合大平移.txt
~~~

[三分之一周界](../../five/prime/mixed/单角三分之一周.md)的[代数复算](混合拉普拉斯.txt)核对了余弦递推、指数差的多项式分解和 $120^\circ$ 处的六个方程。该处的 $64vC$ 各项均非负，右侧为 $-64$。另检验[八分之三周界](../../five/prime/mixed/单角八分之三周.md)中的五个方向的方程及指数差。极限、符号和角度范围由文中论证给出。

~~~sh
python3 -B five/prime/mixed/check_transform.py > /tmp/p-transform.txt &&
  cmp /tmp/p-transform.txt 复核记录/素数边/混合拉普拉斯.txt
~~~

[大平移续篇](../../five/prime/mixed/单角大平移续.md)的[核查](混合大平移续.txt)包含两次各 91 个角度分区代表的检查、23 个开角度区间上的列禁用、六个正实参数的整数加权证书，以及两个 Laurent 行列式。表中的六组不等式用有理数区间验证。八阶角群处还要在复半平面取零点序列，这一步和母图变换的估计依赖文中的解析论证。

~~~sh
python3 -B five/prime/mixed/check_far.py > /tmp/p-far.txt &&
  cmp /tmp/p-far.txt 复核记录/素数边/混合大平移续.txt
~~~

## 混合型的单侧法向与顶点计数

[证明](../../five/prime/mixed/单侧法向.md) · [有限核对](混合单侧.txt)

~~~sh
python3 -B five/prime/mixed/check_side.py > /tmp/mixed-side.txt &&
  cmp /tmp/mixed-side.txt 复核记录/素数边/混合单侧.txt
~~~

[五分之二周界](../../five/prime/mixed/单角五分之二周.md)中位移比有界部分只用解析推导。[位移比无界部分](../../five/prime/mixed/单角大平移再续.md)的[格点检查](混合大平移再续.txt)对两种符号各用 79 个近零方向代表和 181 个双端方向代表。特殊直线上的四个格点检验只使用整个开区间内严格禁用的列。复算需要 Python 3.10 及以上版本。

~~~sh
python3 -B five/prime/mixed/check_fifths.py >/tmp/p-fifths.txt &&
  cmp /tmp/p-fifths.txt 复核记录/素数边/混合大平移再续.txt
~~~

[五分之二周端点](../../five/prime/mixed/单角五分之二周端点.md)的[复算输出](五分之二周端点.txt)包含两种符号各 1,518 组角度符号检查和三组有理数区间线性组合。程序独立于寻找权重的数值优化工具，仅依赖 Python 3.10 及以上版本的标准库。

~~~sh
python3 -B five/prime/mixed/check_pentagon.py >/tmp/p-pentagon.txt &&
  cmp /tmp/p-pentagon.txt 复核记录/素数边/五分之二周端点.txt
~~~

## 另一角严格介于五分之二周与半周之间

[证明](../../five/prime/mixed/单角权重.md)排除的是负实方向。这涵盖位移比有界的全部情形和无穷比值的一部分。[整数权重](单角权重.txt)直接供[核验器](../../five/prime/mixed/check_weights.cpp)读入。[第 5 类叶盒](../../five/prime/mixed/small_weights.txt)用第二个程序重算，两条都必须通过。

~~~sh
c++ -std=c++17 -O3 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all \
  five/prime/mixed/check_weights.cpp -o /tmp/prime-weights &&
  /tmp/prime-weights < 复核记录/素数边/单角权重.txt > /tmp/prime-weights.txt &&
  cmp /tmp/prime-weights.txt 复核记录/素数边/单角权重.log
python3 -B five/prime/mixed/check_small_weights.py >/tmp/prime-small-weights.txt &&
  cmp /tmp/prime-small-weights.txt 复核记录/素数边/近直角权重.txt
~~~

已在本机 Clang 及服务器 GCC 下用未定义行为检查复算，两地的[主清单核验](单角权重.log)和[近直角核验](近直角权重.txt)结果相同。共 720 个根盒、20,042 个树节点。主清单的 SHA-256 为 13fed948e6374d8206fa9eb0e5d057dc99ca0477b081ff4423034ee8fa7cd32f。证明中由薄层极限得到非负方程、将顶点条件转成参数区间等环节仍需人工复核。

## 单角趋零的远位移分支

[单角远位移](../../five/prime/mixed/单角远位移.md)接续上节。第一步是覆盖角域的两套三角多项式。第二步在其余区域检查两个端点的零一列和线性分区，包含所有切分线。只需支持 128 位整数的 C++17 编译器和 Python 3.10 以上的标准库。

~~~sh
c++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all \
  five/prime/mixed/check_weights.cpp -o /tmp/prime-weights &&
  /tmp/prime-weights angular <复核记录/素数边/单角远位移.txt >/tmp/prime-angles.txt &&
  cmp /tmp/prime-angles.txt 复核记录/素数边/单角远位移.log &&
  /tmp/prime-weights mid <复核记录/素数边/单角远位移中段.txt >/tmp/prime-mid.txt &&
  cmp /tmp/prime-mid.txt 复核记录/素数边/单角远位移中段.log
python3 -B five/prime/mixed/check_sector.py 复核记录/素数边/单角远位移子句.txt \
  <复核记录/素数边/单角远位移角域.txt >/tmp/prime-sector.txt &&
  cmp /tmp/prime-sector.txt 复核记录/素数边/单角远位移角域.log
~~~

两台机器分别用 Clang、GCC（均启用未定义行为检查）核验了两套权重和上节的主清单，Python 3.14、3.12 各自核验了分区与子句。以上输出逐字节相同。找权重用过浮点线性规划，找零一列矛盾用过 SAT 求解器，核验均不依赖它们。子句文件每行对应按先序首次遇到的一组不同条件，顺序与角域文件有关。每条子句都要从既有子句用反向单元传播推出。复算不涵盖原型极限、角度约束的解析证明或模型约化。

| 核验输入 | SHA-256 |
|---|---|
| [首段权重](单角远位移.txt) | 584b364bd0471ef449f8cda9c72fe5005944f9d318559ed59b4260e463b2f3c6 |
| [中段权重](单角远位移中段.txt) | 5dfe0b81aff3464589858e65cb3951ed9c97f48a87972aecf58408c9b7c87581 |
| [角域](单角远位移角域.txt) | 49e7ae3f4813b58047f59800eddf0fead2e2c348d94683136a884633fa722962 |
| [子句](单角远位移子句.txt) | 6280cd5a3d430b1ad90d83e468a9342d0d3545294934076ffaf7e709cccc2d40 |
