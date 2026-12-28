# 正十三边形五等分合编本

[本版下载页](https://github.com/yingqi-z20/congruent-polygon-dissections/releases/tag/five-2026-12-29)的单题主包名为 `tridecagon-five.zip`，树包名为 `tridecagon-trees.zip`。使用下文命令时，请把压缩包路径对应到实际下载位置。校验清单见 `SUPPLEMENTS.sha256`。

[合编本 PDF](../../../output/pdf/正十三边形的全等五分.pdf)从[定理 41](../../十三边形.md)开始，沿用各篇的局部式号与定理号。主稿、补充证明和复算记录均有各自的可读源文件。使用合编本时，可从目录跳到所需的论证，再点页脚书名回到目录。

* 第 1 章给出定理和证明路线，第 2 至 9 章是共同归约和伙伴分类。
* 第 10、11 章排除三同心保向非等差角。第 12 章是等差角的新证明。
* 第 13 至 15 章分别给出混合型几何、整数步引理和连续参数检验。
* 第 16、17 章说明交叉核验的范围和复算方法。附录收录共同的代数、凸包和轨道引理。保留其他边数的原记号时，正文给出应用在正十三边形上的理由。

重排使用 Python 3.12、ReportLab 4.4.10、Pandoc 和 XeLaTeX。正文用 TeX Live 中的 Fandol、Libertinus 和 Latin Modern，向量图使用 macOS 自带字体。结构检查另用 pypdf 和 Poppler 的 pdftotext。只阅读或验证数学结论无需安装排版环境。

~~~sh
python3 -B five/thirteen/book/build.py
python3 -B five/thirteen/book/check.py --log tmp/pdfs/tridecagon/proof.log
~~~

从项目根目录执行上面的命令。排版沿用[十一边形合编本排版脚本](../../book/build.py)的通用宏、图形工具与共同证明的摘录范围，改用本题的标题、图示、数值和分支。重排不会改变各原始 Markdown 文件。数学证明的重算命令在[复算记录](../../../复核记录/十三边形/README.md)。

## 主包与可选分割树包

主包 `output/正十三边形五等分-证明与复算.zip` 含合编本、Markdown 手稿、前置引理、C++ 与 Python 源码、原始记录及逐轮校验表。解压后先进入 `tridecagon-five`。主包内的 `README.md` 是阅读入口，`SHA256SUMS.txt` 是文件清单。主包本身可以重新生成全部证据。

~~~sh
python3 -I -S -B five/thirteen/book/bundle.py --tree
python3 -I -S -B five/thirteen/audit.py
python3 -I -S -B five/thirteen/review/sample.py
~~~

第一行检查已解压的主包。第二行核对已存记录的衔接和数值。第三行用本机编译器重算两条特殊角带、292 个比值矩形和最后一轮的 35 条混合型输入。要复核全部有限检验，须依照[复算记录](../../../复核记录/十三边形/README.md)继续。另可在项目根目录运行 [bundle.py](bundle.py) 无参数重建主包，加 `--verify` 校验压缩前后的文件。重排和打包均不需要另一个大文件。

可选包 `output/正十三边形五等分-分割树.zip` 含 1,249 个纯文本文件。三阶的 16 带共同保存在一份文件中，另有 1,120 份等差角记录和 128 份六阶实位移记录，覆盖 1,264 个初始角带。三组树的文件摘要分别在[三阶](../../../复核记录/十三边形/trees/h3/trees.sha256)、[等差角](../../../复核记录/十三边形/trees/ap/trees.sha256)与[六阶](../../../复核记录/十三边形/trees/offset/trees.sha256)。这个包不含混合型的位移检验，后者的逐轮输入和核验器在主包中。

以下在项目根目录执行。如果从单题主包解压目录执行，请把 `--archive` 后的路径改为可选包的实际位置。第一行只查文件名和逐树 SHA-256。第二行解压到临时目录，调用三套整数核验器，核对逐带结果和摘要。运行期间须另有约 3 GB 临时空间，输出位置必须为新目录。

~~~sh
python3 -I -S -B five/thirteen/review/tree_archive.py --verify \
  --archive output/正十三边形五等分-分割树.zip
python3 -I -S -B five/thirteen/review/tree_archive.py --check /tmp/p13-checked \
  --archive output/正十三边形五等分-分割树.zip --jobs 4
~~~

两个压缩文件分别配有 `.zip.sha256`。若要重建与存档相同的树包，可向[树包工具](../review/tree_archive.py)传入 `--generate --jobs 8 --archive /tmp/p13-trees.zip`。还可用 `--pack` 指向 [trees.py](../review/trees.py) 加 `--keep` 后输出的 `trees` 目录。两种方式均要求每一个原始记录的摘要匹配。不同平台可能产生另一套合法的分割树，这时使用 `trees.py` 直接导出并核验新树，保留它自己的核验表。压缩文件的摘要可随压缩库版本改变。

