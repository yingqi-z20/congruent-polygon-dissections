# 正七边形的形式化证明与复核 · PDF 源稿

[阅读 20 页 A4 版](正七边形全等五分不可行的形式化证明.pdf) · [84 页证明详解与两册对照](../details/README.md) · [专题入口](../../README.md) · [数学导读](../../形式化证明导读.md) · [复核报告](../../核验记录.md) · [命令与证据](../../checkpoint/replay/README.md)

本册写给希望了解现行 Lean 主证明的读者。正文讲解推导和核验路径，全部形式化细节见 [Lean 工程](../../formal/)。不需要打开早期计算机辅助证明的合订稿，也不需要运行旧的区间扫描。阅读普通 PDF 即可，目录、页脚及正文中的页码可以跳转。

|要核对的问题|页码|对应证据|
|---|---:|---|
|“五份”是否额外要求凸、连通或保向|3|[原始定义](../../formal/Hepta/Basic.lean)及[无编号表述](../../checkpoint/replay/Regions.lean)|
|从实际放置到有限周期，排除 28 和 42|4 至 7|[有限域传递](../../checkpoint/28阶证明.md)与[最后两个角型](../../checkpoint/42阶收尾.md)|
|为什么覆盖任意群阶，怎样得到相对六阶|8 至 11|[分支索引](../../checkpoint/阅读索引.md)及[相对阶结论](../../formal/Hepta/NoHub.lean)|
|怎样保证连续参数与边界全被覆盖|12 至 15|[整数下界](../../formal/Hepta/OffChord.lean)、[二次式](../../formal/Hepta/OffQuad.lean)、[树的可靠性](../../formal/Hepta/OffSplit.lean)|
|22 棵树和一片叶子的实际数据|16 至 17|[逐项数字表](../../checkpoint/replay/角带六样例.md)、[数值例子](../../checkpoint/replay/ActualLeaf.lean)、[证明体计数](../../checkpoint/replay/leaf-apple.log)|
|哪些结论由内核检查，如何独立重建|18 至 20|[总证明](../../formal/Hepta/DualAll.lean)、[最终输出](../../checkpoint/final-goal.log)、[逐步命令](../../checkpoint/replay/README.md)|

## 重新排版

排版只需普通用户权限。使用 Python 3.10 或以上版本、ReportLab、pypdf、XeLaTeX 与 ctex。TeX Live 需包含 Fandol、Libertinus、Latin Modern、AMS、mathtools、booktabs、fancyhdr、enumitem、hyperref、bookmark 等所用字体及宏包。字符映射使用 TeX Live 所带的 Adobe GB1、mmap、`kpsewhich`，排版脚本调用 Poppler 的 `pdftotext`、`pdffonts` 检查结果。实测包版本见[详解的重排说明](../details/README.md)。排版依赖与 Lean 验证彼此独立。

在本目录运行，输出到自行指定的位置即可。

~~~sh
python3 -B build.py --output ./review-copy.pdf
pdfinfo review-copy.pdf
pdftotext -layout review-copy.pdf review-copy.txt
pdftoppm -scale-to 1100 -png review-copy.pdf review-page
~~~

最后三条为可选的 Poppler 检查。若要留下中间文件，可在第一条命令中加 `--work ./empty-work`，目录需为空或不存在。省略 `--output` 会重新生成本目录的中文 PDF。一般读者无需安装这些排版工具。

- [数学正文](review.tex)采用固定分页。[矢量图](diagrams.py)由复数坐标绘制，示例原型只表示容许形状。
- [生成脚本](build.py)读取实际叶子的 Lean 文件解码整数，核对所有权重和下界符号。每行统计均对照[原始树统计](../../checkpoint/dual/counts.csv)，检查叶数等式及总数。第 20 页载有[核验摘要](../../checkpoint/replay/verified.log)已确认的 23 份分支空环境重放、普通顶层重放和拼接检查。重新排版时若移去该摘要，该页改为提示记录未附全。
- 脚本执行两次 XeLaTeX，再补入[中文与数学字符映射](textmaps.py)，检查页数、纸张、书签、目标页、内部跳转、缺字和越界。每次修改后还应查看渲染结果。固定排版日期有助于在相同环境重现输出字节，字体、TeX 或 Python 包版本变化可能导致字节不同。
- 这里的检查针对排版与取数。确认数学内容须依照[复核步骤](../../checkpoint/replay/README.md)运行 Lean。
