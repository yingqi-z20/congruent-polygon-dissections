# 正七边形不能分成五个全等的多边形并

**2026 年 12 月 28 日已得到无条件的 Lean 证明。** [总定理](formal/Hepta/DualAll.lean)为 `Hepta.not_five : ¬ Hepta.Five 7`。每份允许不连通、非凸、有孔和翻面。唯一的形状要求是原型为有限个有非空内部的闭凸多边形之并，且至少有一个多边形。五个像覆盖整个正七边形，内部两两不交，边界可共用。只要求面积相同的五分可以做到。任意集合的分割问题超出本定理的范围。

[20 页图文导读](manuscript/review/正七边形全等五分不可行的形式化证明.pdf) · [84 页证明详解](manuscript/details/正七边形全等五分的证明详解.pdf) · [按问题查页码和源码](manuscript/details/README.md) · [按声明查文件和行号](manuscript/details/声明索引.md) · [可检索的数学正文](证明详解.md) · [97 页重写版](../output/pdf/正七边形全等五分不可行的形式化证明（重写版）.pdf)

短册第 3 页给出严格的题意。第 4 至 11 页说明为什么不必预设群阶上限。第 12 至 17 页把剩余连续参数归结到整数不等式，并复算一片真实叶子。第 18 至 20 页说明内核验证、附加重放和外部程序各自的作用。

详解分六编、36 章。第 17 至 25 页给出秩下界和 28 阶投影，第 26 至 42 页处理旋转伙伴和公周期 42。第 43 至 69 页处理反射伙伴和一般群阶，第 70 至 82 页消去剩余相对六阶模型。每章末列出可在实际证明依赖中查到的 Lean 声明。两册的重排方式见[导读源码](manuscript/review/README.md)和[详解源码](manuscript/details/README.md)。

|阅读目的|建议入口|
|---|---|
|了解证明和复核结论|[复核报告](核验记录.md) · [数学导读](形式化证明导读.md) · [分支笔记索引](checkpoint/阅读索引.md)|
|核对定理的实际含义|[原始定义](formal/Hepta/Basic.lean) · [展开式](formal/GoalCheck.lean) · [无编号五区域的等价表述](checkpoint/replay/Regions.lean)|
|手算一片叶子|[严格不等式与六章数表](checkpoint/replay/详解数表复核.md) · [第 6 号角带的五组端点](checkpoint/replay/角带六样例.md)|
|重做检查|[逐步命令和预期结果](checkpoint/replay/README.md) · [一键复核](checkpoint/replay/review.py)|
|核对重放结果|[基础归约](checkpoint/replay/linux/freshOffGoal.log) · [22 个角带及分组](checkpoint/replay/README.md) · [顶层](checkpoint/replay/linux/replay/Hepta.DualAll.log) · [拼接蕴含式](checkpoint/replay/linux/goal/clean-join.log)|
|查看实际证明引用|[总定理](formal/Hepta/DualAll.lean) · [分支引用路径](checkpoint/replay/paths-apple.log) · [22 个角带的证明体统计](checkpoint/replay/leaf-apple.log)|
|核对 28 阶和 42 周期的有限表|[28 阶直接消元](checkpoint/replay/rank28.cpp) · [42 周期角型与例外投影](checkpoint/replay/42周期表复核.md)|
|手算一个末端情形|[从五对端点行到六个整数下界](checkpoint/replay/角带六样例.md) · [原脚本的内核核对](checkpoint/replay/LeafRows.lean)|

主定理采用单位外接圆的标准正七边形。[相似变换推论](checkpoint/Similar.lean)给出任意位置、朝向和正尺度的版本。

~~~lean
import Hepta

example : ¬ Hepta.Five 7 := Hepta.not_five
#print axioms Hepta.not_five
~~~

Lean 输出的公理依赖仅为 `propext`、`Classical.choice` 和 `Quot.sound`。总证明没有引入数学公理、`sorry` 或 `native_decide`。无需假定任何外部计算结果。公理检查和证明项追踪见下文的复核表。

## 证明怎样闭合

1. 从真实分割推出对称伙伴、端点方程和角度群核维数界。用有限域投影和四步传递排除 [28 阶](formal/Hepta/Exclude28.lean)。若有旋转伙伴则 [42 必为公周期](formal/Hepta/RotationOrder.lean)，与 [42 周期排除](formal/Hepta/Exclude42.lean)矛盾。
2. 对反射伙伴，利用正三角形频率、六维矩阵族与实轴中心处理没有预设上界的群阶。三份放置对齐后的相对阶只能是六，见 [Five.only_hex](formal/Hepta/NoHub.lean)。
3. 六阶剩余情形的四个实参数与一个连续角度由整数不等式处理。22 个角带的每份证明都覆盖整个起始闭区间，没有额外符号假设。共 1,639,534 个末端情形。这些叶子都由 Lean 内核复算。见[对偶证书推导](checkpoint/六阶对偶证书.md)、[小例子](checkpoint/dual/Mini.lean)与[逐角带计数](checkpoint/dual/counts.csv)。
4. [OffGoal](formal/Hepta/OffGoal.lean)给出 `not_five_of_dual`。[DualAll](formal/Hepta/DualAll.lean)证明其唯一前提并得到总定理。旧路线的 `Offset.Verified` 不在证明依赖中。

## 复核

若只阅读归档证据，在本目录执行 `python3 -B checkpoint/replay/check_record.py`，可核对本机记录、分阶段重建与分支重放。见[已通过的核对结果](checkpoint/replay/verified.log)。这个命令只用 Python 3.10 或以上版本的标准库，不运行 Lean。若要独立重建，请在一份干净的仓库副本中进入本目录，或解压[复核合订本](https://github.com/yingqi-z20/congruent-polygon-dissections/releases/tag/five-17-2026-12-29)后执行下列 Lean 命令。

工具链为 Lean 4.37.1。Mathlib 固定在 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。保留 [lean-toolchain](formal/lean-toolchain)、[依赖锁文件](formal/lake-manifest.json)、[许可证](formal/LICENSE)和[改编说明](formal/NOTICE)。在 `heptagon5` 或主证明压缩包的解压目录运行下列命令。首次使用需要已安装 Elan 和可获取锁定依赖的网络环境。已有依赖缓存时可省去 `lake exe cache get`。

~~~sh
cd formal
export LEAN_NUM_THREADS=1
lake exe cache get
lake build Hepta
lake env lean GoalCheck.lean
lake env lean Audit.lean
lake env lean ../checkpoint/Similar.lean
lake env lean ../checkpoint/replay/Regions.lean
~~~

从空项目缓存构建规模很大。建议先限制并发，核对机器的内存和处理器余量后再调整。要试读单个叶子，可先构建 `Hepta.OffInput`，再运行 `lake env lean ../checkpoint/dual/Mini.lean`。示例还证明篡改一项权重会让这次检查返回假。

若要重做[复核报告](核验记录.md)的多项附加检查，可从本目录运行以下命令。请选一个尚不存在的输出目录。`--no-build` 要求已有合适构建，首次复现去掉该参数。完整分支重放另见[详细说明](checkpoint/replay/README.md)。

~~~sh
LEAN_NUM_THREADS=1 python3 -B checkpoint/replay/review.py ./review-run --no-build
~~~

|核验项目|记录与范围|
|---|---|
|直接检查|[构建](checkpoint/final-build.log)、[目标类型与展开式](checkpoint/final-goal.log)、[相似变换](checkpoint/final-similar.log)|
|声明审计|[Audit.lean](formal/Audit.lean)逐项查询 665 个声明，见[完整输出](logs/lean-audit.log)及[复核结果](checkpoint/final-verify.log)|
|实际证明项|[TraceProof.lean](checkpoint/TraceProof.lean)从私有声明的类型和证明体追踪了 449,519 个声明，见[逐模块计数](checkpoint/final-trace.log)。这是附加审计，不单独重验类型|
|源码完整性|[4,511 项清单](checkpoint/sources.sha256)、[源码范围检查](checkpoint/final-scope.log)、[固定依赖检查](checkpoint/pinned-deps.log)。校验和只用于发现版本差异|

## 信任边界与补充材料

- 主定理由 Lean 逐个模块检查。计算密集部分使用 `decide +kernel`。证明项追踪确认了 22 项根定理和关键几何归约均被实际使用。
- [重放脚本](checkpoint/replay_branches.py)使用 Lean 自己的 `leanchecker`，选取 `Hepta.OffGoal` 和 22 个角带分别从空环境重放，最后在导入环境中重放 `Hepta.DualAll`。此法与单次运行 `leanchecker --fresh Hepta` 的范围和调度不同。重放仍依赖同一个 Lean 内核实现。
- 旧路线[验证器](formal/CheckOffset.lean)的[原生运行](checkpoint/offset-native-v2.log)依赖编译器、运行库及执行环境。更早的 C++ 外部程序扫描过 298,344,016 个盒子。两者都没有被写进总证明。浮点搜索和 Python 编码器仅提供候选，替换它们不会免除内核的检查。
- 另附 [28 阶较短证明](experiments/projective28/README.md)和[更强的纵坐标界](experiments/offset/Vertical.lean)。它们各自可复核，主库保留首次通过的计算分块。
- `checkpoint` 中按日期记录的阶段笔记保留了当时的开放问题，旧手稿也早于总定理。当前结论以[复核报告](核验记录.md)和源码为准。复核合订本内含主证明源码、附加复核程序和核验记录。独立重建不需要搜索补充包、替代证书、旧快照或原作者的构建目录。
