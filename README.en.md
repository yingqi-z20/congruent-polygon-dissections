# Congruent dissections of regular polygons

[中文](README.md) · [Illustrated guide](output/pdf/正多边形等分研究导读.pdf) · [Case index](证明目录.md) · [Checks](VERIFICATION.md) · [Prior work](PRIOR-ART.md)

Can a regular $n$-gon be tiled by $k$ congruent copies of one set? A tile is a finite union of nondegenerate closed polygons. It may be disconnected and have holes. A single plane isometry moves the entire tile. Reflections are allowed. The copies have pairwise disjoint interiors and cover the polygon exactly.

## Five congruent parts · 29 December 2026

| Polygon | Evidence | Files |
|---|---|---|
| Regular heptagon | **Impossible, proved in Lean 4.** The theorem `Hepta.not_five : ¬ Hepta.Five 7` now comes with [additional replay records](heptagon5/checkpoint/replay/README.md) for all 22 sectors. | [Expanded statement](heptagon5/formal/GoalCheck.lean) · [Final proof](heptagon5/formal/Hepta/DualAll.lean) · [Axiom report](heptagon5/checkpoint/final-goal.log) · [Illustrated proof](output/pdf/正七边形全等五分不可行的形式化证明.pdf) |
| Regular undecagon | **Computer-assisted impossibility manuscript.** The final two positive-centre groups account for 960 and 588 parameter records. Each now has an exclusion record. | [Theorem 40](five/十一边形.md) · [PDF](output/pdf/正十一边形的全等五分.pdf) · [Trace](five/positive/logs/trace.tsv) |
| Regular tridecagon | **Computer-assisted impossibility manuscript.** The argument covers 1,120 angular bands for progressions and 188 vertex sets for the remaining mixed case. | [Theorem 41](five/十三边形.md) · [PDF](output/pdf/正十三边形的全等五分.pdf) · [Eight stages](复核记录/十三边形/mixed/summary.txt) |
| Regular heptadecagon | **Preliminary impossibility draft, still on the open list.** Of 3,272 mixed-case records at stage 7, the final tests exclude 3,266 directly and six by further subdivision. | [Draft](five/十七边形.md) · [15-page PDF](output/pdf/正十七边形的全等五分-初稿.pdf) · [Final tests](five/seventeen/缩减.md) · [Run records](复核记录/十七边形/README.md) |

The heptagon proof uses only `propext`, `Classical.choice` and `Quot.sound`. Its 22 terminal sectors are part of the kernel proof. The base reduction and all 22 sectors were separately replayed from fresh environments. The top module was replayed with its imports. This release checked the evidence without rebuilding Lean. The [undecagon orbit lemmas](five/positive/formal/README.md) cover a discrete step. The undecagon, tridecagon and heptadecagon manuscripts still require independent review of the mathematical reductions, coverage and numerical bounds. None of the three has a full formal proof here.

For the heptadecagon we reran the algebra, rotations, order-three branch, direct non-progression branch, mixed initial domains and final stage. We sampled the two other band searches and independently encoded [27 local contradictions in Z3](audit/seventeen_smt.py). The [audit](VERIFICATION.md) identifies the large intermediate computations still relying on archived runs. Run `python3 -B audit/records.py` with Python 3.10 or later for the record checks. Rebuild instructions are in the [heptagon](heptagon5/README.md), [undecagon](复核记录/十一边形/README.md), [tridecagon](复核记录/十三边形/README.md) and [heptadecagon](复核记录/十七边形/README.md) directories. Most prose is in Chinese.

## Prime-sided polygons

**[Generalized conjecture by yingqi-z20](CONJECTURE.md).** For every prime $p\ge 5$, the only possible numbers of congruent parts below $p$ for a regular $p$-gon are $1,2,4$. Equivalently, no dissection exists for any integer $k$ with $4<k<p$, even allowing reflections, holes and disconnected parts.

The original five-part conjecture is the case $k=5$. The smallest new case asks whether a regular heptagon can be divided into six congruent parts. It remains open. The [conjecture page](CONJECTURE.md) relates both statements to earlier public questions.

[This release](https://github.com/yingqi-z20/congruent-polygon-dissections/releases/tag/five-17-2026-12-29) includes a heptadecagon replay bundle, a reviewed heptagon proof archive and two PDFs. [Download the previous supplements](https://github.com/yingqi-z20/congruent-polygon-dissections/releases/tag/five-2026-12-29) for the undecagon and tridecagon subdivision trees and an alternative compact heptagon certificate. All Lean sources for the main heptagon proof are in the repository.

## Constructions and case counts

![A regular decagon and a regular dodecagon. Every color in a drawing is one tile.](concrete/fourteen.svg)

Both examples have **14 tiles**. The [decagon](concrete/10-14/README.md) and [dodecagon](concrete/12-14/README.md) come with exact coordinates and two coverage checks. [Download the project](https://github.com/yingqi-z20/congruent-polygon-dissections/archive/refs/heads/main.zip) and open `题表.html` for the table, or `concrete/sector_examples/index.html` for [12 new illustrations](concrete/sector_examples/README.md) with exportable coordinates. The illustrations instantiate two previously described families.

Of 542 unknown cells in the [frozen baseline](baseline/README.md), this project has 28 positive cases, one formal impossibility theorem, two impossibility manuscripts and 511 cases still on its own work list. External drafts for $(12,15),(12,21),(12,27)$ are flagged separately. The [30 positive cases](baseline/proofs.csv) include two outside the table. The 28 existence arguments rely on mathematics beyond the finite checks, including [rounding on infinite graphs](families/整数化.md). The [equilateral triangle with seven parts](triangle7/交接.md) and [decidability for general inputs](decidability/README.md) remain open.

Adaptations of [RegThree](https://github.com/dtq1997/polygon-dissection/tree/cca097a75c1275f8a2d561c9a6cfe4070d8b05ca/RegThree) retain their [attribution](heptagon5/formal/NOTICE) and [Apache 2.0 license](heptagon5/formal/LICENSE). Multiple OpenAI Codex agents contributed to exploration, drafting and review. The hosting account does not designate a personal author. This research has not undergone peer review. No priority claim is made. Please cite the commit, file and evidence type. [Corrections and earlier sources](https://github.com/yingqi-z20/congruent-polygon-dissections/issues) are welcome.
