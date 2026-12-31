# 正素数边形五等分的复核记录

[研究索引](../../five/prime/README.md) · [旋转伙伴的独立复算](../旋转伙伴/README.md) · [保向非等差](../../five/prime/direct/README.md)

按边数汇总的反证稿另有[十九边形](../十九边形/README.md)、[二十三边形](../二十三边形/README.md)与[二十九边形](../二十九边形/README.md)的复核记录。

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
 
## 三阶分组的四分之一界

[证明与核验入口](../../five/prime/third/README.md) · [八带](三阶四分之一.txt) · [三十二带](三阶四分之一复算.txt)

两个尺度在两种分带下均通过。记录中的比为共同中心到母图中心的距离，除以第一个外侧放置相对共同中心的平移长度。这些极限计算得到充分大边数的必要条件，不构成三阶分组的完整排除。

## 三阶分组的五分之一界

[证明和命令](../../five/prime/third/五分之一.md) · [公共扇区](三阶扇区.txt) · [双等号](三阶双等号.txt) · [八带](三阶五分之一.txt) · [三十二带](三阶五分之一复算.txt)

两种分带和两个尺度均通过。双等号处另用五张有限树和有理多项式核对，包含角度趋于零的一侧。

## 三阶分组的六分之一界

[证明和命令](../../five/prime/third/六分之一.md) · [扩大扇区](三阶扇区扩展.txt) · [双等号](三阶双等号.txt) · [八带](三阶六分之一.txt) · [三十二带](三阶六分之一复算.txt)

两种分带和两个尺度均通过，未预设外侧旋转方向。比例较小的情形仍须研究。

## 混合非等差角的双端半圈条件

[条件和证明](../../five/prime/mixed/半圈.md) · [接触数推论](../../five/prime/mixed/半圈接触.md) · [分阶计数](混合半圈.txt) · [两端解](混合半圈清单.txt) · [见证核验](混合半圈核验.txt) · [位集合重算](混合半圈复算.txt)

两套程序以不同的方法枚举全部 $18\le h\le600$，就每个 $(h,a,b,d)$ 是否存在两端赋值得到相同的清单。共 73,941,210 组，173 组有解，零未决。日志中 limits 记子问题达到预算次数，粗段遇到预算需继续细分，单点也可能由另一端的矛盾排除。第一套启用未定义行为检查。程序重算的是角度方程的必要条件，几何可实现性不在这项检查内。

~~~sh
c++ -O3 -std=c++17 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all \
  five/prime/mixed/half.cpp -o tmp/half
tmp/half 18 600 >tmp/half.lst 2>tmp/half.log
python3 -B five/prime/mixed/check_half.py tmp/half.lst tmp/half.log
python3 -B five/prime/mixed/half_bits.py 18 600 tmp/half.lst
~~~

[反射轴论证](../../five/prime/mixed/反射轴.md)进一步排除这 173 组的几何实现。对公共窗口中的全部轨道，一次用多项式基生成，另一次用模二消元后代回整数等式，逐组逐项结果相同。632 种轨道的循环空隙至多为五。由半径界和内切圆上的两条反射轴，检查 1,108 次闭区间覆盖，零未决。仅在双端半圈假设下推出 $h>600$。

~~~sh
python3 -B five/prime/mixed/check_axes.py > tmp/axes.txt &&
  cmp tmp/axes.txt 复核记录/素数边/混合半圈反射轴.txt
python3 -B five/prime/mixed/axes_mod2.py > tmp/axes2.txt &&
  cmp tmp/axes2.txt 复核记录/素数边/混合半圈模二.txt
~~~

### 分段扩展至 3198 阶

[模二递推和正确性论证](../../five/prime/mixed/模二递推.md) · [分段日志与见证](半圈递推/) · [合并核验](半圈合并核验.txt)

上述 600 阶原记录保留，现用第三套程序从 18 阶重新起算，分五段覆盖 531 种阶数。以两种方法另算参数总数，并逐组代回两端原整数方程。共 24,878,028 组三元组，59,754,293,478 组四元组，1,082 组通过。通过者的 $z$ 均为一。分别用轨道生成和模二行消元核对 3,924 种轨道，再作 2,926 次反射轴覆盖检查，无未决。于是满足双端假设的反例必须有 $h\ge3204,\ p>3h\ge9612$。没有对其余放置给出同样的阶数界。

从原始输出复核如下。合并程序要求分段连续、不重叠，日志与见证数量吻合。

~~~sh
set -e
m=five/prime/mixed
r=tmp/half-all
mkdir -p tmp
python3 -B "$m/join_basis.py" --max-h 3198 --out "$r" 复核记录/素数边/半圈递推/*.log
python3 -B "$m/check_half.py" --max-h 3198 "$r.lst" "$r.log"
python3 -B "$m/check_axes.py" --table "$r.lst"
python3 -B "$m/axes_mod2.py" --table "$r.lst"
~~~

从头重算五段可用下面的命令。原计算在另一环境中启用 GCC 未定义行为检查。各段之间不传递中间状态。

~~~sh
set -e
mkdir -p tmp/basis
c++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all five/prime/mixed/half_basis.cpp -o tmp/basis/run
lo=18
for hi in 2100 2520 2802 3018 3198
do
  tmp/basis/run "$lo" "$hi" >tmp/basis/h"$hi".lst 2>tmp/basis/h"$hi".log
  cmp tmp/basis/h"$hi".lst 复核记录/素数边/半圈递推/h"$hi".lst
  cmp tmp/basis/h"$hi".log 复核记录/素数边/半圈递推/h"$hi".log
  lo=$((hi+6))
done
~~~

### 无阶数上限的推论

[角标比的中区](../../five/prime/mixed/半圈中区.md)用两端角度方程、最近顶点的相位和[射线下界](../../five/prime/mixed/半圈强制.md)，排除 $1/32\le a/h\le7/16$。它先对一块子区合并同角标格点，再在全域进行九层角度检验。后者保留全部 853 个预算未决区。投影到网格后三层检验的未决角度盒依次为 379、23、0。[计数](半圈相位/中区.txt)由下列命令生成，分区的每个子区域都用平面三元组求交核对顶点，布尔无解均由第二套列传播再核。

~~~sh
sh five/prime/mixed/halfphase/check.sh tmp/halfphase > tmp/halfphase.log 2>&1
cmp tmp/halfphase.log 复核记录/素数边/半圈相位/中区.txt
~~~

[大角排除](../../five/prime/mixed/半圈大角.md)把结论加强到 $a/h<1/32$。半径 21 的分区保留 8,504 个区域（含 48 个未决区），再用 [792 组整数积分权重](半圈相位/大角权重.txt)与逐级角度投影，五层分别余 97、137、43、1、0 组盒与方向。[计数](半圈相位/大角.txt)可仅用 C++17 和标准库 Python 复算。

~~~sh
sh five/prime/mixed/halfphase/high.sh tmp/halfphasehi >tmp/halfphasehi.log 2>&1
cmp tmp/halfphasehi.log 复核记录/素数边/半圈相位/大角.txt
~~~

[小角标排除稿](../../five/prime/mixed/半圈传播.md)以 $0<a/h<1/32$ 为范围。发布核验的 [half31.py](../../audit/half31.py) 检查 16,201 条常规权重、361 条高阶权重、每组的闭区间覆盖，并把高阶表里的 361 个盒按文中的 $I=0,e=-1$ 输入 $h\le65536$ 的相位检验。见[复算输出](../../audit/31/half-low.log)。这些步骤从给定权表出发，没有逐轮证明剩下的盒恰为这 361 个。项目的[小角全链记录](半圈相位/小角.txt)给出了六层计数，和手稿逐行相符。分区和中间检验触及预算的候选继续保留。全链复算命令如下，需要更多计算时间。

~~~sh
python3 -B audit/half31.py
JOBS=3 sh five/prime/mixed/halfphase/low.sh tmp/half-low
~~~

[角标差为半圈](../../five/prime/mixed/半圈对径.md)用对径位置的和、差归入短步族。[角标差的阶为三](../../five/prime/mixed/半圈三分差.md)将所有阶数归入 1,470 个横轴区间，[主核验](半圈三分差.txt)与[复算](半圈三分差复算.txt)分别使用掩码和行传播，均无未决。由此双端半圈下可直接使用差的阶大于三的各项界。

~~~sh
python3 -B five/prime/mixed/check_diff3.py > tmp/diff3.txt
cmp tmp/diff3.txt 复核记录/素数边/半圈三分差.txt
clang++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all five/prime/mixed/check_diff3.cpp -o tmp/diff3
tmp/diff3 > tmp/diff3alt.txt
cmp tmp/diff3alt.txt 复核记录/素数边/半圈三分差复算.txt
~~~

[三族短步](../../five/prime/mixed/半圈短步.md)利用两半中部的六项周期，由三个起点推出三族任意阶数的结论。[起点结果](半圈短步.txt)独立按模二行消元及原整数方程核对，不需要读取原有见证。

[六十度附近](../../five/prime/mixed/半圈近六分之一.md)排除了三个角标差同时小于等于 $\sqrt h/2$ 的情形。先检验两个端点的 12 类方向以及零附近的 736 组符号参数，再检查四种最近顶点的格点约束。两个布尔求解器都对外层不完整的行保留互斥，只在内层要求左右两行相等。[结果](半圈近六分之一.txt)另比较了 600 阶以内的旧表。12 月 31 日更正 $Y'=-1$ 时交点横坐标也应反号的问题，原先的 746 组样本改为覆盖全部分段的 736 组，重跑后结论不变。

~~~sh
python3 -B five/prime/mixed/check_strip.py > tmp/short.txt &&
  cmp tmp/short.txt 复核记录/素数边/半圈短步.txt
python3 -B five/prime/mixed/check_near_half.py > tmp/near.txt &&
  cmp tmp/near.txt 复核记录/素数边/半圈近六分之一.txt
~~~

[六段周期](../../five/prime/mixed/六段周期.md)在同一假设下排除 $3|a-h/6|+|b-h/2|\le h/100000$。复用上面的粗分和零附近检验，另对两个中心各检验 444 组精确参数，得到方向选择、两个角度误差的符号及[有理常数界](六段周期.txt)。短弧相位引理、六段递推和两端交界的推导仍需独立数学复核。

~~~sh
python3 -B five/prime/mixed/check_six_sectors.py > tmp/prime/tan31/sixsector.log &&
  cmp tmp/prime/tan31/sixsector.log 复核记录/素数边/六段周期.txt
~~~

[两层递推](../../five/prime/mixed/两层递推.md)的最后一个覆盖式线性组合有[整数核验](两层递推.txt)，合并后只剩两个非负项，右边为 $-3$。另用有理角对照符号和递推的 401 组输入仅作回归，任意长度的论证在正文。

~~~sh
python3 -B five/prime/mixed/check_layers.py > tmp/layers.txt &&
  cmp tmp/layers.txt 复核记录/素数边/两层递推.txt
~~~

[六十度到直角之间的排除](../../five/prime/mixed/半圈中段.md)使用最近顶点的两参数分区。两块矩形上共检验 1,214 个有理代表点，合并后有 102 种不同的许可列集合。[两套布尔搜索](半圈中段.txt)均证明必须有一个相距 $2|b-h/2|$ 步的占用位置。

~~~sh
python3 -B five/prime/mixed/check_band.py > tmp/band.txt &&
  cmp tmp/band.txt 复核记录/素数边/半圈中段.txt
~~~

## 共同中心的整性

[证明稿](../../five/prime/共同中心整性.md)与[分圆字符引理](../../five/prime/分圆字符.md)的证明对所有 $p\ge11$ 同时进行。[常数检验](分圆字符.txt)仅核对初值、乘积估计及几个辅助阶下稀疏多项式的分类。有限检验不替代一般代数推导。

~~~sh
python3 -B five/prime/check_character.py
~~~

## 偶数相对阶的位移分母

[证明稿](../../five/prime/偶阶分母.md) · [整数核算](../../five/prime/check_even.py) · [输出](偶阶分母.txt)

~~~sh
python3 -B five/prime/check_even.py > /tmp/p-even.txt &&
  cmp /tmp/p-even.txt 复核记录/素数边/偶阶分母.txt
~~~

在周期 1 至 200 直接代入有理递推，核对最小公分母。整数程序另对 32,600 个本原字符与阶为 $h$ 的字符的乘积作检查，核对了按真因数求和时出现的 38,584 个零和。最后直接用整数递推计算 $5F_{6545}$ 与平方根的向上取整。一般整除式用到的端点和字符论证须另行检查。

## 近对称极限的奇数阶检验

[奇数阶证明](../../five/prime/mixed/分母的奇数阶.md)中的运算对所有素数 $p\ge11$ 使用同一组恒等式。先用 [python-flint 程序](../../five/prime/mixed/trace_moments.py)得到[有理多项式和结式](奇数阶.txt)，再用[标准库程序](../../five/prime/mixed/check_trace.py)从这些系数出发，改用平移作用在幂函数上的算法。已核对 220 个插值点各四个值、三次消元共 66 个值以及两个最终结式的精确有理值。见[交叉核对](奇数阶交叉.txt)。两套程序分别使用 Python 3.12.16 配合 python-flint 0.9.0 和 Python 3.14.7 标准库，未复用矩阵计算代码。需要审查的共同前提包括反射迹公式、插值的次数及[平移有限性](../../five/prime/mixed/有限极限平移.md)中的几何归约。

~~~sh
python3 -B five/prime/mixed/trace_moments.py > /tmp/five-trace.txt &&
  cmp /tmp/five-trace.txt 复核记录/素数边/奇数阶.txt
python3 -B five/prime/mixed/check_trace.py > /tmp/five-trace-check.txt &&
  cmp /tmp/five-trace-check.txt 复核记录/素数边/奇数阶交叉.txt
~~~

第二步直接读取本目录中的记录，不使用第一步的临时输出。第一步用不同版本的多项式库时，即使运算结果相同，也可能需要核对输出格式。

## 角差直线的整数消元

[三个截面](../../five/prime/mixed/角差系数.md)与[整数消元](../../five/prime/mixed/角差消元.md)给出 204 组参数，其中 $k$ 的大小不受限。用于[角差直线定理](../../five/prime/mixed/角差直线.md)。

* [标准库实现](../../five/prime/mixed/angle_jets.py)用稀疏 Laurent 多项式及整数行变换，输出[全部 204 行](角差直线.txt)。前四列为 $i,j,b,e$，后三列为最高求导阶数、整数行变换的总次数界以及所得目标的非零整数倍数。
* [另一套实现](../../five/prime/mixed/check_angle_jets.py)用 SymPy 作二阶展开、余式和导数计算，用 python-flint 求系数矩阵的整数 Hermite 标准形。读取上一步输出中的角标和截断阶数，重新检验枚举范围及目标，不需要其中给出的倍数。[交叉结果](角差直线交叉.txt)还核对 $w=1$ 的多项式余式。两套计算都通过 190 个零阶检验和 14 个最高二阶检验。

~~~sh
python3 -B five/prime/mixed/angle_jets.py > /tmp/five-angle-jets.txt &&
  cmp /tmp/five-angle-jets.txt 复核记录/素数边/角差直线.txt
python3 -B five/prime/mixed/check_angle_jets.py > /tmp/five-angle-cross.txt &&
  cmp /tmp/five-angle-cross.txt 复核记录/素数边/角差直线交叉.txt
~~~

第一步用 Python 3.14.7，第二步用 Python 3.12.16、SymPy 1.14.0、python-flint 0.9.0。两套程序都使用相同的切向求导及约化原理，仍需独立审查这些数学步骤及余下三种模式的结式界。

## 角差的一元变号

[实参数引理](../../five/prime/mixed/角差变号.md)用于[一元根与其余频率的比较](../../five/prime/mixed/角差碰撞.md)。它不需要指定 $p$。在核对误差时，第二个特殊点附近整数程序的比较门槛由一改为 $6/5$，覆盖角度取整和方向小区间的合计误差 $14\pi/50+8\pi/128<6/5$。以下均为调整后的记录。

* [整数程序](../../five/prime/mixed/angle_sign.py)检查了 4,795 个严格异号的方块，第二个特殊点附近另检查 256 个归一化区间，见[第一份输出](角差变号.txt)。
* [Arb 复核](../../five/prime/mixed/check_angle_sign.py)使用 python-flint 0.9.0，直接对三角函数的参数区间算界。采用不同的方块划分与取点步长，607 个方块及 512 个归一化区间均通过，见[第二份输出](角差变号交叉.txt)。

~~~sh
python3 -B five/prime/mixed/angle_sign.py > /tmp/angle-sign.txt &&
  cmp /tmp/angle-sign.txt 复核记录/素数边/角差变号.txt
python3 -B five/prime/mixed/check_angle_sign.py > /tmp/angle-sign-arb.txt &&
  cmp /tmp/angle-sign-arb.txt 复核记录/素数边/角差变号交叉.txt
~~~

两种检验共用相同的参数变换，参数矩形以外的论证和两个特殊点的归约仍需数学审查。

## 避开三对特殊相位

[加强的变号引理](../../five/prime/mixed/变号窗口.md)比上一节多检查三对相位都不落在负一或本原三次根上。结合[重数比较](../../five/prime/mixed/碰撞重数.md)给出 $p\ge59$ 的必要条件。[全表](变号窗口.txt)共有 37,347 条。[核验记录](窗口核验.txt)为整数与 128 位 Arb 两条路径的合并输出。

~~~sh
python3 -B five/prime/mixed/check_windows.py 复核记录/素数边/变号窗口.txt
python3 -B five/prime/mixed/check_windows.py 复核记录/素数边/变号窗口.txt --arb
~~~

第二条需 python-flint，实测 0.9.0。两条路径共用同一组区间、同一角度避让与覆盖检查。用下列方式可另提议一张表，允许浮点提议不同。复核只使用核验通过的表。

~~~sh
c++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all \
  five/prime/mixed/angle_windows.cpp -o /tmp/angle-windows
/tmp/angle-windows > /tmp/angle-windows.txt
python3 -B five/prime/mixed/check_windows.py /tmp/angle-windows.txt
~~~

## 固定边数的混合分支平移下界

[定理和证明路线](../../five/prime/mixed/固定边数下界.md)使用上一节的变号窗口和下节的单位根检验。走[有理化路线](../../five/prime/mixed/角差有理化.md)时无需另验角差秩的消元。[伙伴角差](../../five/prime/mixed/伙伴角差.md)的九个有理不等式可用下列命令复核。预期输出为 22、294、476、572、591、545、447、313、157。

~~~sh
python3 -B - <<'PY'
from fractions import Fraction as Q
for n in range(1, 10):
    b = 2 - Q(22*n, 413)**2
    h = 1 - Q(22*(26-n), 700)**2 / 2
    assert b > Q(7, 4) and h > 0
    print(1000 * (b**4 - 6*b**2 - 3 + 8*b*h) // 1)
PY
~~~

## 变号单位根

[两种角差定理](../../five/prime/mixed/两种角差.md)的最后一步要核对单位根的阶与二阶必要条件。首个检验只需 Python 标准库，第二个检验使用 SymPy（实测 1.14.0）。分别对照[第一张表](变号单位根.txt)和[第二张表](变号单位根复核.txt)。

~~~sh
python3 -B five/prime/mixed/clean_roots.py | cmp - 复核记录/素数边/变号单位根.txt
python3 -B five/prime/mixed/check_clean_roots.py | cmp - 复核记录/素数边/变号单位根复核.txt
~~~

* 第一条按 $s/\gcd(s,210)\le8$ 枚举 68 个阶。对模 $s$ 的第一个下标 $i$，可选同乘一个单位使之等于 $\gcd(i,s)\bmod s$。这是在 $s/\gcd(i,s)$ 下取逆再用中国剩余定理避开其余素因子。用一个含本原 $s$ 次根的素域作必要条件筛选，每个保留项仍须在整数多项式环模 $\Phi_s$ 满足零和。直接计算式 (5)，结式用分次后的 Sylvester 行列式。
* 第二条取 $210,420,\ldots,1680$ 全部因子的并。遍历 $0\le i\le j<s$，对每个基幂乘上本原根的各次幂后求迹，以二的幂加权再模 $2^{89}-1$ 作为筛选。最后对每个保留项核实其所有共轭的模方和严格为零。另从原始的两项 Schur 乘积直接计算余式，使用符号变量保留三个频率权重的公共平移及分圆域单位的一阶项。二者均消去。结式用 SymPy 检查。

两种检验得到相同的 14 组本原下标及相同的 14 个整数，所有素因子属于 $\{2,5,19\}$。两条路径共用阶数界、分组等价关系和极限方程，不能替代对这些步骤的独立审查。

## 端点的有限投影

[有限投影引理](../../five/prime/有限投影.md)和[三阶与六阶的应用](../../five/prime/单个位移.md)可直接按证明核对。[共同中心保向型](../../five/prime/保向单个位移.md)使用以下小规模整数比较，见[程序](../../five/prime/check_residue.py)和[输出](剩余次数.txt)。

~~~sh
python3 -B five/prime/check_residue.py | cmp - 复核记录/素数边/剩余次数.txt
~~~

程序按试除法生成一万以内的全部素数，在有理数中比较乘积。对 $5^f-1$ 只完全去掉一千以内的素因子，用余数和一千的幂比较，限制剩下的因子个数。末尾的多项式计算在模五的六次商环中进行，还有两次多项式辗转相除。整数检验不涉及具体母图边数。

## 六重根和判别式

[九项多项式的六重根](../../five/prime/mixed/六重根.md)中多项式长除法、三次乘积、两个二次分解和末表均可用 SymPy 再核。[伙伴角差](../../five/prime/mixed/伙伴角差.md)使用的余弦下界部分仅用有理运算。前半检查所有 $31\le P<59$ 的奇数分母和相应奇数分子，后半的九项覆盖所有 $P\ge59$。没有调用任何具体边数的几何程序。

~~~sh
python3 -B five/prime/mixed/check_sixfold.py | cmp - 复核记录/素数边/六重根.txt
~~~

## 六阶实位移的中心上界

[几何证明](../../five/prime/sixth/README.md)与[运行说明](../../five/prime/sixth/区间.md)给出两域的归一化、二十种局部状态和整数核验。编译时均启用未定义行为检查。Clang 用 64 带核对[相位域](六阶中心/相位.txt)和[圆盘域](六阶中心/圆盘.txt)，GCC 用 256 带复算[相位域](六阶中心/相位复算.txt)和[圆盘域](六阶中心/圆盘复算.txt)。四项未决数均为零。搜索提出的清单要用另一种布尔枚举核验，两次运行使用同一份几何核验源码。早期缺少转角与位移交叉误差的探索性数据不参与证明。

[欧氏长度加强版](../../five/prime/sixth/二倍平方.md)改用平方和条件。512 带的[相位域](六阶中心/二倍平方相位.txt)、[圆盘域](六阶中心/二倍平方圆盘.txt)和 128 带的[相位复算](六阶中心/二倍平方相位复算.txt)、[圆盘复算](六阶中心/二倍平方圆盘复算.txt)均已清零。四次使用同一 GCC 构建。
