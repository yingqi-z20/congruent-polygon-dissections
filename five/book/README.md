# 正十一边形五等分合编本

[本版下载页](https://github.com/yingqi-z20/congruent-polygon-dissections/releases/tag/five-2026-12-29)的单题主包名为 `undecagon-five.zip`，树包名为 `undecagon-trees.zip`。使用下文命令时，请把压缩包路径对应到实际下载位置。校验清单见 `SUPPLEMENTS.sha256`。

[合编本 PDF](../../output/pdf/正十一边形的全等五分.pdf)按[定理 40](../十一边形.md)的反证顺序编排。正文给出四编，附录给出必要的共同引理和复核记录。合编本使用各篇原来的式号和定理号。某些附录保留七边形的符号和常数，正文和[第一章衔接说明](衔接.md)指定改用十一边形时的假设与数值。结论不以七边形的结论为前提。

| 要复查的内容 | 合编本 | 原文件 |
|---|---|---|
| 结论、量词、依赖与分支顺序 | 第 1 章 | [定理 40](../十一边形.md) |
| 旋转伙伴的角度分类、反射伙伴八型 | 第 5、7、8、28 章 | [代数复核](../review/代数复核.md) |
| 三阶分组的覆盖和逻辑 | 第 6、30 章 | [三阶分组](../h3/证明.md)、[逐盒核验](../review/h3.cpp) |
| 六阶实位移、等差角的逐盒证书 | 第 9、11、22、24、30 章 | [六阶消元](../offset/证明.md)、[六阶核验](../review/offset_tree.cpp)、[等差角核验](../review/ap_tree.cpp) |
| 保向非等差及其有理角域 | 第 10、23、25、30 章 | [定理 33、34](../../oddsmall/direct11.zh.md)、[逐点比对](../review/compare_planar.py) |
| 负中心的整数角与半周移位 | 第 12、13、30 章 | [定理 39](../../oddsmall/negative11.zh.md) |
| 正中心顶点集合、单侧空隙、最后两组 | 第 14 至 16 章 | [十组](../mixed/证明.md)、[末两组](../positive/证明.md) |
| 前后两轮的域及其来源 | 第 16、17、30 章 | [逐行表](../positive/logs/trace.tsv)、[中间域](../../复核记录/十一边形/续算域.tsv)、[逐域重算](../review/transfer.py) |
| 边界样点、局部判空与强制选列 | 第 16、17、30 章 | [来源核验](../review/boundary_trace.py)、[局部赋值](../review/paired_trace.py) |
| 本轮校订和计算证据的有效范围 | 第 17、29、30 章 | [逐项复核](../review/严谨复核.md)、[计算复核](../review/计算复核.md) |
| 从头运行和核对证书 | 第 17 章 | [复算记录](../../复核记录/十一边形/README.md) |

## 重排合编本

只读 PDF 或复算定理不需要排版环境。以下命令均在项目根目录执行。排版使用 Python 3.12、ReportLab 4.4.10、Pandoc 3.15 和 TeX Live 2026 的 XeLaTeX。图中中文与拉丁字母用 macOS 本机的华文黑体、Arial、Georgia 系列，字体路径见 [figures.py](figures.py)。正文使用 TeX Live 内的 Fandol、Libertinus 和 Latin Modern。其他系统可先替换图用字体。检查时另需 pypdf 6.21.4 和 Poppler 的 pdftotext。

~~~sh
python3 -B five/book/build.py
python3 -B five/book/check.py --log tmp/pdfs/undecagon/book/proof.log
~~~

[排版程序](build.py)中的章节表和截取起止处给出各章来源。图形用向量绘制。工作文件在项目下的临时目录中，默认两次编译，禁用外壳命令。使用 <code>--proof</code> 可只编译一遍临时稿。合编时省去部分重复标题与七边形专属段落，并在若干摘录开头补出符号定义和假设。第 9 章给出第 22 章差分论证需要的核向量与子式。第 26 章只保留通用的剪开和局部引理，第 27 章明确区分通用跨度下界和七边形算例。PDF 的正文链接跳到相应章节，源码、完整计算记录及专用检验器见目录中同名文件。单独运行 [check.py](check.py) 可在没有编译日志时检查已交付文件的页码、书签和跳转。它只检查文档结构。

## 专题材料包

~~~sh
python3 -I -S -B five/book/bundle.py
python3 -I -S -B five/book/bundle.py --verify
~~~

[打包程序](bundle.py)将合编本、所用手稿、源码、输入表、三阶分割树、三份归一化证书和复核记录收进项目的 output 目录。保留原有相对路径。包中包含若干被交叉引用的共同引理附带的旧材料，十一边形只需按上面的复算记录运行。未收录个人环境、早期探索目录、缓存、编译产物和其他项目的完整工作区。

压缩包外有同名 SHA-256 校验文件，包内清单记录每个内容文件的摘要。在解压后的顶层目录可运行下列任一命令检查清单。

~~~sh
shasum -a 256 -c SHA256SUMS.txt
python3 -I -S -B five/book/bundle.py --tree
~~~

摘要用于发现漏传与意外改动。验证证明仍须逐项核对数学条件和计算。


### 可选的原始分割树

另一个文件 <code>output/正十一边形五等分-分割树.zip</code> 只含等差角、六阶实位移两支的分割树和观测。主包已含三阶分割树、这两个分支的逐带统计、散列值和核验器。阅读证明或用原搜索器重算都不需要另一个包。下面命令直接从树文件验证，无需浮点选点。在主包解压后的目录运行时，请按文件实际保存位置指定路径。

~~~sh
python3 -I -S -B five/review/trees.py --jobs 2 \
  --replay output/正十一边形五等分-分割树.zip
~~~

[程序](../review/trees.py)核对树包文件清单、镜像替换和两份摘要。默认使用本机原始树，加 <code>--linux</code> 可在临时目录重建另一套原始树并核验，同样可以在任一平台运行。若要核验另一编译器提出的不同清单，使用下列前两条命令分别重新导出，或在相应程序中使用 <code>--read-dir</code> 直接读取对应的原始树目录。每张清单都必须通过几何检查。第三条用于从本次归档版本的树目录重建原始树包。

~~~sh
python3 -I -S -B five/review/ap_trace.py --keep --out /tmp/ap-trees
python3 -I -S -B five/review/offset_trace.py --keep --out /tmp/six-trees
python3 -I -S -B five/review/trees.py \
  --pack /tmp/ap-trees/trees /tmp/six-trees/trees
~~~

不同平台给出的清单可能有同值选择。等差角中 $h=9$ 且首个接触顶点为 $p_0$ 时有 268 处[镜像互换](../../复核记录/十一边形/trees/mirror.tsv)。六阶实位移检验有 1,424 个[字段差异](../../复核记录/十一边形/trees/offset-mirror.tsv)，全部对应实轴上的边界取样点。几何理由见[计算复核](../review/计算复核.md)第七、八节。
