# 怎样复核正七边形的全等五分证明

本目录提供[主证明](../../formal/Hepta/DualAll.lean)的附加核验。题意和结论见[复核报告](../../核验记录.md)。选择核验方式时，注意区分阅读记录、重做检查、从空环境重放。以下命令均从包含 `formal/` 与 `checkpoint/` 的目录开始。

若是第一次阅读，可从 [20 页图文版及查证页码](../../manuscript/review/README.md)开始。第 16 页与下文使用同一个实际证书样例。[84 页详解与按问题对照表](../../manuscript/details/README.md)给出从定理到证明项的推导和核对路径。

[全量档案核对](verified.log)已通过。读者可直接检查[完整源码清单](../sources.sha256)、[主要分支的实际引用路径](paths-apple.log)和[独立重建的产物比对](linux/goal/full-compare.log)。

## 只读档案

只需 Python 3.10 或更高版本的标准库。无需下载 Mathlib。

~~~sh
python3 -B checkpoint/verify_proof.py --sources-only
python3 -B checkpoint/check_scope.py
python3 -B checkpoint/replay/check_record.py
~~~

- 第一条逐文件比较[项目清单](../sources.sha256)。第二条扫描源码、导入图和角带文件。正则扫描只能帮助发现疏漏。
- 第三条把编译后的导入图、声明记录、原始统计和复建日志互相核对。加 `--local-only` 可跳过第二次构建及分支重放的档案。脚本在关键文件、角带、记录或计数不一致时以非零状态退出。
- `python3 -B checkpoint/replay/test_evidence.py` 在内存中改动若干记录进行反测。它先确认原记录可通过，然后检验误写顶点数、缺少审计行、角带丢失、私有声明不一致、把普通重放误写成空环境重放等情形是否会被拦下。还检查实际叶子中的数字改动和声明名误写。另检查相位下标与两份秩分布的改动。另在公共空弧证书中改变列的臂号、权重、夹逼系数或省略等号的位置格式，并改写样例报告和一条依赖记录。还分别改动详解索引的定义行和声明名。批次反测覆盖漏项、重复、顺序错误、子日志不一致和重放方式误标。见[27 项反测](tests.log)。这些测试只检查档案核对程序。
- 对压缩包本身，可另用 `python3 -B checkpoint/package_proof.py verify /path/to/archive.zip` 核实文件列表、CRC、内部 SHA-256 清单以及存在时的同名 `.zip.sha256` 旁证文件。清单支持版本比对。任何人都可以重新产生一份清单，它本身不证明文件来源或数学正确性。

## 重新运行 Lean

使用 [lean-toolchain](../../formal/lean-toolchain) 指定的 Lean 4.37.1 和[原有 Git 锁文件](../../formal/lake-manifest.json)。第一次获取依赖时需要网络。若依赖缓存完整可省略 `lake exe cache get`。复现原版本无需执行 `lake update`。

~~~sh
export LEAN_NUM_THREADS=1
(cd formal && lake exe cache get)
python3 -B checkpoint/replay/review.py ./review-run
~~~

报告目录必须尚不存在。脚本不覆盖档案。默认请求 Lake 的 `--no-cache --rehash --fail-fast build Hepta`。这些参数不能清除以前生成的本地项目产物。若希望从项目空缓存开始，请在新路径解压复核包，在运行上述命令前确认没有 `formal/.lake/build`。Mathlib 可使用匹配的缓存。若只想在已有产物上重做检查，可运行

~~~sh
export LEAN_NUM_THREADS=1
python3 -B checkpoint/replay/review.py ./review-existing --no-build
~~~

[本机实测](review-apple.log)使用 `--no-build --compare-branches`。命令输出中的本机 Python 绝对路径缩写为 `python3`，[23 个分支的比较](comparison-apple.log)另列。`--compare-branches` 先后需要导入多个大环境，在内存较小的机器上可能引起较多交换读写，可以先运行不带这个参数的版本。

[review.py](review.py) 首尾都检查项目源文件的哈希，还会重做下列核对。脚本能帮助复现研究记录，主证明不调用它。单独验证数学结论可以只执行原有 Lean 命令。

~~~sh
cd formal
export LEAN_NUM_THREADS=1
lake build Hepta
lake env lean GoalCheck.lean
lake env lean Audit.lean
lake env lean ../checkpoint/Similar.lean
lake env lean ../checkpoint/replay/Regions.lean
lake env lean ../checkpoint/dual/Mini.lean
lake env lean --run ../checkpoint/TraceProof.lean --modules
lake env python3 -B ../checkpoint/replay/statement.py
lake env lean --run ../checkpoint/replay/Paths.lean
lake env lean --run ../checkpoint/replay/JoinAudit.lean
lake env lean --run ../checkpoint/replay/AxiomAudit.lean --graph
lake env lean --run ../checkpoint/replay/LeafAudit.lean
lake env leanchecker -v Hepta.DualAll Hepta.VerifiedLines
~~~

只想看一个足以动手修改的例子时，可先运行 `lake build Hepta.OffInput`，再单独运行 `Mini.lean`。它在有五条局部符号假设的节点证明一次矛盾，同时证明一处权重改动会使检查失败。它不承担整个角带的证明。

## 从空内核环境重放

全分支重放会多次检查公共依赖，耗时显著高于通常的项目复核。每次 `--fresh` 只选择一个完整模块名。下一条在已有产物上先重做上一节检查，再核对 23 份导入闭包，最后进行分支重放。省去 `--no-build` 可从需要构建的源码开始。

~~~sh
export LEAN_NUM_THREADS=1
python3 -B checkpoint/replay/review.py ./review-replay --no-build --fresh-branches --jobs 1
~~~

仅核对 23 份导入闭包而跳过大规模重放，用 `--compare-branches` 替换 `--fresh-branches --jobs 1`。若在有足够空闲内存和处理器的机器上增大 `--jobs`，每个重放仍单独使用一个 Lean 线程。以单个角带试运行，可从 `formal/` 执行

~~~sh
export LEAN_NUM_THREADS=1
lake env lean --run ../checkpoint/replay/JoinAudit.lean 6
lake env leanchecker -v --fresh Hepta.Dual06Join
~~~

[replay_branches.py](../replay_branches.py) 也支持选择若干角带、基础部分 `base` 及最后拼接 `top`。单个角带只覆盖这个角带及上游依赖。默认 23 份空环境重放覆盖 `OffGoal` 与 22 个角带根，之后在导入环境重放 `DualAll`。另一个可选命令是 `lake env leanchecker -v --fresh Hepta`，它把整个项目一次送入空环境。本次档案记录的是分支方式。重复使用同一 Lean 内核有助于发现构建或导入问题，不能排除内核自身的共同缺陷。

## 各项检查能说明什么

### 一、比较题目本身

[AuditStatement.lean](AuditStatement.lean) 单独编写了参数为 n、k 的命题。只引用 Mathlib。内部两两不交使用显式下标与不等式。[statement.py](statement.py) 从参考文件的模块搜索路径移除项目库，随后让 [CompareStatement.lean](CompareStatement.lean) 分别导入二者。程序取出 `Hepta.not_five` 的实际类型，只收集**类型本身**和独立陈述需要的声明。两边重复的声明须相同。依赖中只允许 [Basic.lean](../../formal/Hepta/Basic.lean) 里的六个定义以及 Lean 为二维向量记法生成的 `Hepta.vertex._proof_1`。这个辅助命题是 `(1 + 1).AtLeastTwo`。

在 `mkEmptyEnvironment 0` 上重放 18,554 个声明，内核确认实际类型与 `HeptagonReference.impossible 7 5` 定义相等，`Eq.refl` 直接通过。比较环境中没有总定理。参数改为 (8,5) 和 (7,4) 后，内核判定均不定义相等。这两个反测不对另外两道分割问题作数学判断。见[本机记录](statement-apple.log)。

[Regions.lean](Regions.lean) 另外证明一个数学上的等价性。它只需项目的 `Hepta.Basic` 和 Mathlib。定义 `Piece` 将区域写成非空有限族有限点集凸包的并，每个凸包内部非空。有限点集的凸包紧，因此闭。列表长度可以通过重复已有的点达到三，非空内部条件保留，重复点不会把退化图形变成合法的多边形。反向则直接忘掉列表顺序和重复项。

用 `Set.ncard = 5` 表达恰有五个不同区域。无限集的 `ncard` 为零，故由这个条件可取有限枚举。两两全等允许选其中任何一份作原型，整平面等距同构保持凸包和内点。反向枚举的单射性来自每份内部非空且两两不交。Lean 得到 `Hepta.Review.statement_iff (n : ℕ) : FiveRegions (polygon n) ↔ Five n`，见[本机输出](regions-apple.log)。这份等价证明不引用最终结论。

### 二、核对公理、声明和导入

[TraceProof.lean](../TraceProof.lean) 读取 `.private` 声明，从目标递归遍历类型与证明体用到的常量，拒绝超出允许范围的公理及不安全或部分声明。它也检查关键归约与 22 个角带定理确实在这条依赖路径上。见[逐模块计数](../final-trace.log)。

[Paths.lean](Paths.lean) 从 `Hepta.not_five` 开始，按声明类型和证明体的引用做广度优先遍历，只沿项目模块前进。对互归纳定义同时计入同组名字。默认查询 [Audit.lean](../../formal/Audit.lean) 列出的 665 个声明。见[路径表](paths-apple.log)中的 633 行 `On` 和 32 行 `Off`。前者依次给出模块、目标名、边数和一条路径。后者只表示总定理不依赖该声明，不能据此判断它是否正确。要查看某一条路径，可在 `formal/` 中运行

~~~sh
lake env lean --run ../checkpoint/replay/Paths.lean Hepta.Layout.not_28 Hepta.not_five_of_verified
~~~

[AxiomAudit.lean](AxiomAudit.lean) 只从当前 Lean 工具链的内建搜索路径另行导入 `Init`，比较三项公理的 `ConstantInfo`，并比较实际闭包中所有也出现在 `Init` 的声明。它再检查项目的每个导入模块中有无 `axiomInfo`，包括总定理没有使用的声明。

[图记录](axioms-apple.log)中每个 `Module` 行给出模块名、模块常量条目数、归入本模块的实际依赖数和直接导入的项目模块名。`Shared` 行记录多个模块中出现的同名声明。例如两个模块都生成了函数展开等式 `Hepta.tip.eq_1`。检查同名声明的类型、层级参数以及整体 `ConstantInfo`。52 次额外出现全部相同，8 次属于总定理可达的名字。按环境给出的所属模块计数即可避免重复。不对编译器生成的等式引理赋予额外假设。

[check_record.py](check_record.py) 用源文件中的导入关系复核编译后的项目导入图，另外把依赖表与 `TraceProof` 的逐模块计数对照。它检查 2,284 个六阶末段角带模块均贡献了声明。24 个模块只有导入（含 `Hepta` 入口）。另有六个含声明模块不在总定理的实际依赖中，分别是 `CheckedTwin`、`OffCrate`、`OffMix`、`OffPair`、`OffTicket` 和 `OffCheck`。原生验证器的部分上游几何引理仍被共用。

### 三、核对角带和末端证明数量

[LeafAudit.lean](LeafAudit.lean) 不读脚本原始树、生成器或统计表。它从每个 `S<i>.done` 的类型核对角带号、`Segment.first` 和空符号列表，顺着证明体追踪 `Closed.bisect`、`Closed.fork`、具名子证明和 `Tree.sound`。第 7 号早期生成器将树写为具名定义，其余角带直接内联。两种表示都要走到底。

遍历时另查脚本解码深度、路径长度、观察编号、脚本叶的权重列表长度、非负系数所引用的不等式编号、严格符号复用时的下标及极性、尾部多余数据。脚本的几何意义、同一观测能否复用、整数不等式等仍由形式化的 [OffClause](../../formal/Hepta/OffClause.lean) 和 [OffSplit](../../formal/Hepta/OffSplit.lean) 等证明保证。

[实际证明体统计](leaf-apple.log)前 12 列可与[候选树计数](../dual/counts.csv)对照。`B` 是角度二分，`F` 是符号分类，`C` 是脚本叶，`R` 是直接矛盾叶。`rays` 为加权和次数，`reuse` 为严格符号复用次数，`terms` 为加权和的总项数。最后两列 `blocks`、`named` 分别统计 `Tree.sound` 的直接应用和从该角带根引用到的下级具名证明数。每个命名子证明只访问一次，重复引用会报错。计数与结构检查属于额外核对，不能单凭查到的数字认定定理成立。

#### 跟读一片叶子

打开 [Dual06Part0018](../../formal/Hepta/Dual06Part0018.lean) 搜索 `goal0049x12`。该子证明从整个初始闭区间和三条已有符号开始。在 `a841.select 1` 取右支，再在 `a841.select 4` 取左支，得到第 1206 行的 `stop`。后加入的符号排在列表前面，五个符号依次为

~~~lean
[(a841.select 4).lo, (a841.select 1).hi, (a841.select 3).hi,
 (a1355.select 6).lo, (a1355.select 5).hi]
~~~

[Mini](../dual/Mini.lean) 把两条脚本抽出来，方便只构建到 `Hepta.OffInput` 即可试验。[ActualLeaf](ActualLeaf.lean) 则直接导入原角带模块，读取 [a841](../../formal/Hepta/Dual06Clauses02.lean) 和 [a1355](../../formal/Hepta/Dual06Clauses03.lean)。编码最低四位表示有三项，每项包含一个从零开始的约束编号和两个端点的乘数。计算结果为

|编号|左端权重|右端权重|
|---:|---:|---:|
|0|4,294,967,294|4,201,264,413|
|2|2,069,718,246|1,906,803,988|
|3|2,969,054,235|3,225,671,373|

将三项代入 [Quad.term 与 sum](../../formal/Hepta/OffQuad.lean)，再取 [Row.floor](../../formal/Hepta/OffChord.lean)。Lean 用 `decide +kernel` 确认了下列两个整数三元组。见[本机公理输出](actual-leaf.log)。

|整数下界|原证书|只将编号 3 的两个权重置零|
|---|---:|---:|
|$L$|990292164387080708694016|−36013851252405604244914176|
|$M$|2170120604832957994598400|−74655831096760742557728768|
|$R$|1596022781832287133188096|−38568799569892839065157632|

左列满足 $L,R>0$ 且 $M\ge 0$，所以整个区间都矛盾。右列连端点严格为正都不满足，检查返回 `false`。这里只说明修改后的证书失效，无法由此推断几何上存在可行解。若需单独复算，从 `formal/` 运行

~~~sh
export LEAN_NUM_THREADS=1
lake build Hepta.Dual06Part0018
lake env lean ../checkpoint/replay/ActualLeaf.lean
lake env lean ../checkpoint/replay/LeafRows.lean
~~~

[逐项算例](角带六样例.md)给出五对端点行、加权后三个仿射式和整数下界的全部中间数。[补充证明](LeafRows.lean)在本机从实际几何脚本读回 50 个整数系数，检查原权重与改动后的共 30 个加权系数、6 个整数下界和两次布尔结果。见[内核核验输出](leafrows.log)。主库不导入此文件。另在本目录用 `python3 -B leaf_numbers.py` 可从端点行出发，以 Python 整数重算并对照文档。它不重做几何推导。

### 四、确认各分支正好组成总证明

[JoinAudit.lean](JoinAudit.lean) 先检查总证明体确实是 `not_five_of_dual` 对 `all_closed` 的应用。展开后，把 `not_five_of_dual` 和 22 个 `S<i>.done` 替换成相应类型的 23 个变量并构造函数。把原定理逐个代回，必须恢复原来的展开项。把函数本身送入空内核环境重放。所需的 18,933 个声明不含这 23 个定理、`all_closed` 或 `not_five`。[本机记录](join-apple.log)给出了该蕴含式的检查结果。这里没有给 Lean 环境增加分支公理。

带 `base` 或角带编号参数运行同一程序，会在单独导入相应分支时与导入完整项目时比较该分支定理的整个实际声明闭包。结合各分支的实际重放，可检查分支证明与拼接时用到的声明相同。`leanchecker` 的 `--fresh` 会把导入及本模块的声明交给 Lean 自己的重放器。Lean 重放器跳过 `unsafe` 与 `partial` 常量，所以上述对总证明实际依赖中这两类常量的单独检查仍有用途。


### 五、从源码复点其他角带和表格

`check_record.py` 的 `early_counts` 只检查选定的生成源码的布局与数量。对 28 阶的 343 组三元下标检查是否恰好遍历 $0,\dots,6$。每组再检查三个七进制参数。对 [Q42](../../formal/Hepta/Checked42.lean) 按第一个角指数核对目录的 42 个枚举批次，对 [X42](../../formal/Hepta/CheckedX42.lean) 核对 14 个模块的 686 组下标。最后两个角型 19 和 22 的六条直线，各自应有模 42 互素且不超过 21 的六个代表。实际共 36 张区间证书、82 个区间。只涉及这两个角型，其他角型有各自的论证。

对于 [ProgressAll](../../formal/Hepta/ProgressAll.lean) 的等差角证书，分别核对每个 $h$ 与其互素的 $a$，其中 $0<a<h/2$。每个 $a$ 对应 22 个起始角区，参数为 $(h,1260a/h,30i)$，$0\le i\le 21$。逐个检查根命题及其引用列表，并核对内部二叉分支数加上模块间的拼接数与根数等于叶数。对 [TipData](../../formal/Hepta/TipData.lean) 的五张表，`pick` 有三个孩子，`split` 有两个孩子，须有 `done = 1 + split + 2·pick`。

|相对阶 $h$|互素代表 $a$|起始角区|叶子|
|---:|---|---:|---:|
|9|1、2、4|66|34,165|
|12|1、5|44|26,245|
|15|1、2、4、7|88|46,889|
|18|1、5、7|66|38,003|
|合计|12 个|264|145,302|

|表|[H3](../../formal/Hepta/TipH3.lean)|[F2](../../formal/Hepta/TipF2.lean)|[F3](../../formal/Hepta/TipF3.lean)|[S2](../../formal/Hepta/TipS2.lean)|[S3](../../formal/Hepta/TipS3.lean)|合计|
|---|---:|---:|---:|---:|---:|---:|
|叶子|139|13|84|46|545|827|

这些数字与第 3 节对六阶所做的证明体检查来源不同，不用其中一种计数推断另一种。实际数学覆盖以 Lean 验证过的声明和[证明引用路径](paths-apple.log)为准。例如 `X42.checked` 是两个命题的合取，列为 `Off`。[ChooseX42](../../formal/Hepta/ChooseX42.lean) 分开调用 `layer0` 和 `layer1`，[逐模块追踪](../final-trace.log)中对应的子模块仍活跃。

### 六、直接消元复核 28 阶计算

[rank28.cpp](rank28.cpp) 是可以省略的外部交叉检查。它与原证明共用[数学定义](../28阶证明.md)，没有调用 Lean 或证书生成器。第一条路径从五个放置重建 $\mathbf F_{29}$ 上的 $56\times56$ 矩阵并作高斯消元。视角用 $d^j r^t S^s$ 表示，右乘 $d^k r^l S^b$ 后得到 $(j+(-1)^s k,t+(-1)^s l,s+b)$，按 $4,7,2$ 分别取模。权重由平移先经反射、再旋转、最后投影计算。第二条路径对每个频率，从两个标准基向量出发，用除法依次解出下一步的 $y$ 和 $x$。最后用固定向量空间的维数相加，同第一条路径逐输入对照。两条路径共用模运算及七次根选取。

~~~sh
out=$(mktemp -d)
c++ -std=c++17 -O2 -Wall -Wextra -Werror checkpoint/replay/rank28.cpp -o "$out/rank28"
"$out/rank28" > "$out/results.log"
cmp "$out/results.log" checkpoint/replay/rank28.log
~~~

[本机输出](rank28.log)所示，117,649 组六元组的维数逐组一致。全零输入的维数为 12。证明在[位移投影的非零性](../../formal/Hepta/SixCoordinates.lean)处保证六元组非零，剩余 117,648 组按核维数分别如下。

|核维数|0|1|2|3|4|
|---|---:|---:|---:|---:|---:|
|非零输入|91,998|22,920|2,652|66|12|

这里的最大值 4 来自外部复算。主证明所用的是 [Exclude28](../../formal/Hepta/Exclude28.lean) 的 `six` 与 `eight`，无需这个更小的数值。各次检查的输入不必符合真实分割的全部必要条件。推理只需所有实际输入均落在已验证范围中。

### 七、重算 42 周期角型和一个例外

[角型和例外投影复核](42周期表复核.md)给出 15 个代表及每行对应的相位和规范角型。`check_record.py` 会重新运行标准库版的[角型计算](angles42.py)，核对[输出](angles42.log)。对 C++ 两份程序，只检查存档中的秩分布、总数及界。要亲自重复整矩阵消元，请按上述第六节和第七节链接中的命令运行。其中 [rank42.cpp](rank42.cpp) 将 84 阶消元与七个频率的三步传递逐输入比较，[结果](rank42.log)包含两例核维数达到 7 的归一化输入。

### 八、追踪详解数表并手算一片严格不等式叶子

见[详解数表复核](详解数表复核.md)。[脚本](proof_tables.py)重算第 9 和 20 章的有限域筛选，按编号复点第 21、25、27 和 29 章的数表，并逐节点验证公共空弧证书。第 25 章的[小样例](GapExample.lean)只需四行相加，另用 Lean 检查原表矛盾与放宽后有解。`check_record.py` 会复算[数字记录](proof-tables.log)，核对[391 项补充路径](table-paths.log)和[样例的公理输出](gap-example.log)。重新生成路径和公理输出的命令列在该文末尾。

### 九、从书中的简称找到声明

[声明索引](../../manuscript/details/声明索引.md)列出 306 个章节位置及源文件行号。[检查程序](check_refs.py)将章末的 174 项逐一与正文对照，检查其余简称、源码位置、目录页码连续性与[284 个公开名称的路径](reader-paths.log)。主工程中第 34 章的样例是私有子证明，按源码位置核对。完整页码与书签的对应关系另由详解排版脚本检查。

## 怎样解释两次构建和重放

1. 本机为 Apple Silicon，Linux 为 x86-64。两端均用 Lean 4.37.1，提交号 `6be762c4573d467cf3159beda61a8e74cc269a36`。[依赖核对](../pinned-deps.log)列出九个仓库的锁定提交及已跟踪文件状态。Linux 使用[路径清单](path-manifest.json)，便于在私有临时目录共享完全对应的外部依赖。原 `lakefile.toml` 声明的是 Git 依赖，故 Linux 出现一行 `source kind (git/path)` 提醒。档案保留原始消息。对比常规输出时只去除这一条已知的完整提示。主证明包仍使用 Git 锁文件。
2. [缓存清单](imported.sha256.gz)解压为 14,132 项外部包 `.ir` 及 `.olean` 系列文件的相对路径和 SHA-256，合计 2,744,914,008 字节。逐文件与本机包缓存比对，见[记录](verifyimports.log)。九个仓库中八个有这类比对项，`Cli` 没有。没有把依赖缓存的所有文件或整个 Lean 工具链列入这张表。
3. [第一次 Linux 构建](primary/top-build.log) 是增量构建的收尾。本机由 Linux 取回了主版的 2,284 个角带模块构建产物，校验后复用。因此最终两台机器的目标、665 项公理查询、依赖追踪和相似推论均相符，仍不能据此声称有两次从项目空缓存开始的独立构建。
4. 另一次 Linux 构建从没有项目 `.lake/build` 的新目录开始。先构建 2,217 个基础子模块和当时的导入入口。再检查目录没有 `Dual*.lean` 和 `Dual*.olean`，由固化的 22 棵树再生 2,284 个模块和 22 个 JSON 清单，核对 SHA-256 后补入最终入口、`DualAll` 和新的角带模块。两段都用 `lake --no-cache --rehash --fail-fast build Hepta`，分别设置 6 与 24 个线程。这里从头构建的是项目本身，外部包采用上面的缓存。独立性仅限项目构建目录和生成产物，两次 Linux 构建使用同一主机、工具链和外部库。
5. 由[源码导入图](local-report.log)，`Hepta.OffGoal` 连同依赖含 2,216 个项目模块，22 个角带的导入并集有 2,949 个。交集 665 个，故合计 4,500 个。另有 `Hepta.DualAll` 和仅含导入的 `Hepta.VerifiedLines`、`Hepta`。这里交集大小恰巧也为 665，与公理查询条数无关。空环境分支重放针对第一次 Linux 项目，核对拼接时还进行了 23 个参数的窄导入比较。

### 重放原始记录

[基础归约](linux/freshOffGoal.log)和下表中的 22 个角带分别使用 `--fresh`。点角带编号可查看单项实际模式、退出码和用时。分组仅为安排计算。每组汇总与子进程日志逐一核实，最后结束的 18 号见 C 组。

|批次|角带原始日志|成功项数|
|---|---|---:|
|独立计时|[06](linux/fresh6.log)|1|
|[单独核对 07](linux/branches7lake.log)|[07](linux/replay/Hepta.Dual07Join.log)|1|
|[A](linux/branchesA.log)|[00](linux/replay/Hepta.Dual00Join.log) · [01](linux/replay/Hepta.Dual01Join.log) · [05](linux/replay/Hepta.Dual05Join.log) · [08](linux/replay/Hepta.Dual08Join.log) · [13](linux/replay/Hepta.Dual13Join.log) · [14](linux/replay/Hepta.Dual14Join.log) · [20](linux/replay/Hepta.Dual20Join.log)|7|
|[B](linux/branchesB.log)|[02](linux/replay/Hepta.Dual02Join.log) · [03](linux/replay/Hepta.Dual03Join.log) · [04](linux/replay/Hepta.Dual04Join.log) · [10](linux/replay/Hepta.Dual10Join.log) · [11](linux/replay/Hepta.Dual11Join.log) · [12](linux/replay/Hepta.Dual12Join.log)|6|
|[C](linux/branchesC.log)|[09](linux/replay/Hepta.Dual09Join.log) · [15](linux/replay/Hepta.Dual15Join.log) · [16](linux/replay/Hepta.Dual16Join.log) · [17](linux/replay/Hepta.Dual17Join.log) · [18](linux/replay/Hepta.Dual18Join.log) · [19](linux/replay/Hepta.Dual19Join.log)|6|

[顶层批次](linux/branchesTop.log)中的 [DualAll](linux/replay/Hepta.DualAll.log) 是普通重放。另比对[两次构建的顶层](linux/goal/clean-top.log)、[抽出 23 个参数的拼接证明](linux/goal/clean-join.log)和[逐一比较各参数所在的小导入环境](linux/goal/audit-join.log)。[清单](linux/files.sha256)列出 65 项 Linux 材料。[全量核对](verified.log)末行的含义是档案彼此吻合。它不会重新运行 Lean。

### 各次运行花了多久

下表是本次运行的实测时间。外部依赖已缓存，共享主机上另有并发计算。这些数据不能作为换一台机器后的时间保证。

|工作|条件|实测时间|
|---|---|---:|
|[本机复核](review-apple.log)|已有构建，单线程，含 23 次分支声明比较|19 分 01 秒|
|[Linux 复建第一阶段](linux/rebuildBase.log)|空项目构建目录，6 线程|5,531.01 秒|
|[Linux 复建第二阶段](linux/rebuildFull.log)|沿用第一阶段的基础模块，24 线程|9,995.23 秒|
|基础归约单独重放|从空内核环境开始，含公共依赖|27,804.32 秒|
|第 6 号角带单独重放|从空内核环境开始，含公共依赖|6,137.64 秒|
|其余角带的单项重放|按各自子进程记录，最短 07 号、最长 18 号|5,922.63 至 25,349.76 秒|

前两次 Linux 编译时间分别取自构建命令的 `elapsed`，不包括另行生成源码、比对文件或重放。几个角带会并行运行，共同依赖也会多次重放。不能把各个时长相加当作实际等待时间。每个重放单独核对模式和退出码，另外将 21 个角带与顶层的各自记录逐一对回五个批次的开始、结束和成功计数。第 6 号角带与基础归约的两份记录由独立计时命令产生。

### 检查所用的 Lean 实现

在 `formal/` 下可从 `lean --print-prefix` 找到工具链目录。其 `src/lean` 中相关文件的 SHA-256 列在[本机清单](checker.sha256)。下列定位针对本次固定版本，帮助核对重放的含义。

|文件|核对内容|
|---|---|
|`LeanChecker.lean`|`replayFromFresh` 收集目标和导入声明，在 `mkEmptyEnvironment` 上重放。`replayFromImports` 在导入环境上重放当前模块|
|`Lean/Environment.lean`|`withImportModules` 经 `importModules` 默认读取至 `.private` 层级。这里的默认 `trustLevel` 为 0|
|`Lean/Replay.lean`|`Kernel.Environment.replay` 筛除不安全与部分声明后，逐项调用内核，另核对生成的构造子和递归子。相同名字的兼容重复定理有去重处理|
|`Lean/Util/FoldConsts.lean`|`ConstantInfo.getUsedConstantsAsSet` 统计类型和值中的常量引用，并处理归纳定义、构造子和递归子|

[TraceProof](../TraceProof.lean) 等给出的 449,519 指按该常量遍历方法加上整组互归纳名字得到的闭包。它没有统计解释器或编译器运行时的调用。重放比对是用同一内核检查声明，无法独立验证该内核的实现。若要检查上述四个文件和本机外部缓存，以下两条额外命令可从 `formal/` 运行。只有在相同版本和匹配的缓存布局下才预期全部哈希一致。

~~~sh
ck="$PWD/../checkpoint/replay"
(cd "$(lean --print-prefix)/src/lean" && shasum -a 256 -c "$ck/checker.sha256")
gzip -cd "$ck/imported.sha256.gz" | shasum -a 256 -c -
~~~

### 另做项目产物比较

[compare_products.py](compare_products.py) 比较同一系统上先后独立生成的两个 Lake 工程。在两个构建目录不同且所有产物为不同文件的前提下，逐项核对 `.olean`、`.olean.private`、`.olean.server`、`.ir` 和 `.ir.sig`。它不比较时间戳、构建日志、C 文件或平台相关可执行程序。若环境不同，二进制差别本身不足以否定数学结论。命令从含两个解压目录的父目录运行，输出目录不得已存在。

~~~sh
python3 -B first/checkpoint/replay/compare_products.py first/formal second/formal --out comparison
~~~

[history.py](history.py) 另用于比对本研究早期的四份源码快照，仅在保有那些历史压缩包的原工作区使用。复核合订本保留[比对输出](history.log)，无需获取历史文件就能验证总定理。

