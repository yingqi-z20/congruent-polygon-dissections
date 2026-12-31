# Congruent dissections of regular polygons

[中文](README.md) · [Illustrated guide](output/pdf/正多边形等分研究导读.pdf) · [Case index](证明目录.md) · [Checks](VERIFICATION.md) · [Prior work](PRIOR-ART.md)

Can a regular $n$-gon be tiled by $k$ congruent copies of one set? A tile is a finite union of nondegenerate closed polygons. It may be disconnected and have holes. A single plane isometry moves the entire tile. Reflections are allowed. The copies have pairwise disjoint interiors and cover the polygon exactly.

## 31 December 2026

**[Correction](families/勘误.md)**. The previous two-order estimate undercounted the tail. The sufficient lower bound for the smaller order in the short range rises from 32,768 to **42,500**. See the [revised interval](families/扩展/README.md) and the new argument for four cases requiring orientation-preserving motions. These arguments still need review.

* [Geometric results in Lean](formal/README.md) include the diameter criterion, reflection obstructions for six tiles, the translation classification and the [two fourteen-tile constructions](formal/Poly/Coordinates.lean). A separate [triangle count theorem](formal/TrianglePieces/README.md) gives sharp minima when $k\mid 2n$.
* The [rounding library](integerization/README.md) proves a finite local rule and a general dissection criterion under explicit hypotheses. The [regular nonagon in 24 parts](existence/Existence/Nine.lean) now has a Lean proof with no extra assumptions, including the certificate inputs. The other 32 existence manuscripts still need individual checks.
* [Orientation-preserving constructions](existence/Existence/Direct.lean) include cutting a regular $2d$-gon into $td$ congruent parts for integers $d\ge 2$ and $t\ge 1$. The existence result was already known.
* The 23-gon and 29-gon now have preliminary five-part impossibility arguments. The [triangle with seven tiles](triangle7/general/README.md) has new necessary conditions on orientations. All three remain on the project's open list.

[Release](https://github.com/yingqi-z20/congruent-polygon-dissections/releases/tag/progress-2026-12-31) · [Geometry and triangle counts](https://github.com/yingqi-z20/congruent-polygon-dissections/releases/download/progress-2026-12-31/poly-lean.zip) · [Rounding](https://github.com/yingqi-z20/congruent-polygon-dissections/releases/download/progress-2026-12-31/integerization-lean.zip) · [Nonagon and orientation-preserving constructions](https://github.com/yingqi-z20/congruent-polygon-dissections/releases/download/progress-2026-12-31/existence-lean.zip) · [Checksums](audit/release31.sha256)

## 30 December 2026

[That release](https://github.com/yingqi-z20/congruent-polygon-dissections/releases/tag/progress-2026-12-30) adds five computer-assisted existence manuscripts. The regular decagon admits [16](hexagon/ten16/证明.md), [18](hexagon/ten18/证明.md) and [28](hexagon/ten28/证明.md) parts, the regular 15-gon [16](hexagon/fifteen16/证明.md), and the regular 30-gon [26](hexagon/thirty26/证明.md). The first construction uses only rotations and translations. Two implementations checked the weights on 7,091,731 convex cells and the associated paths. The proofs rely on [general rounding arguments](families/README.md). Full tile coordinates have yet to be extracted.

[New families](families/扩展/README.md) include $3a$ or $6a$ parts for every regular $da$-gon with integers $a\ge3800$ and $d\ge1$. The threefold result uses only orientation-preserving motions. The sixfold result allows reflections. The revised interval also uses [earlier work](PRIOR-ART.md). The general arguments still need review.

## Five congruent parts

| Polygon | Evidence | Files |
|---|---|---|
| Regular heptagon | **Impossible, proved in Lean 4.** The theorem `Hepta.not_five : ¬ Hepta.Five 7` now comes with [additional replay records](heptagon5/checkpoint/replay/README.md) for all 22 sectors. | [Expanded statement](heptagon5/formal/GoalCheck.lean) · [Final proof](heptagon5/formal/Hepta/DualAll.lean) · [Axiom report](heptagon5/checkpoint/final-goal.log) · [Illustrated proof](output/pdf/正七边形全等五分不可行的形式化证明.pdf) |
| Regular undecagon | **Computer-assisted impossibility manuscript.** The final two positive-centre groups account for 960 and 588 parameter records. Each now has an exclusion record. | [Theorem 40](five/十一边形.md) · [PDF](output/pdf/正十一边形的全等五分.pdf) · [Trace](five/positive/logs/trace.tsv) |
| Regular tridecagon | **Computer-assisted impossibility manuscript.** The argument covers 1,120 angular bands for progressions and 188 vertex sets for the remaining mixed case. | [Theorem 41](five/十三边形.md) · [PDF](output/pdf/正十三边形的全等五分.pdf) · [Eight stages](复核记录/十三边形/mixed/summary.txt) |
| Regular heptadecagon | **Computer-assisted impossibility manuscript.** An internal review is complete. External review is pending. | [Main text](five/十七边形.md) · [Review](five/seventeen/独立复核.md) · [Logs](复核记录/十七边形/独立复核/README.md) |
| Regular 19-gon | **Preliminary impossibility draft, still listed as open.** The final stage reports no undecided cases across 617 bands. | [Main text](five/十九边形.md) · [Final tests](five/nineteen/末轮.md) · [Replay](复核记录/十九边形/README.md) |
| Regular 23-gon | **Preliminary draft, still open.** The last 402 bands of the mixed branch were replayed. | [Draft](five/二十三边形.md) · [Checks](复核记录/二十三边形/README.md) |
| Regular 29-gon | **Preliminary draft, still open.** The last 154 bands of the mixed branch were replayed. | [Draft](five/二十九边形.md) · [Checks](复核记录/二十九边形/README.md) |
| Regular nonagon | **Open.** Two specified placements yield packings with density approaching 1. Exact coverage remains open. | [Progress](five/nine/README.md) · [Checks](five/nine/复核.md) |

The heptagon proof uses only `propext`, `Classical.choice` and `Quot.sound`. Its 22 terminal sectors are part of the kernel proof. The base reduction and all 22 sectors were separately replayed from fresh environments. The top module was replayed with its imports. We checked the archived heptagon evidence without rebuilding its full branch tree. The [undecagon orbit lemmas](five/positive/formal/README.md) cover a discrete step. The undecagon, tridecagon and heptadecagon manuscripts still require independent review of the mathematical reductions, coverage and numerical bounds. None of the three has a full formal proof here.

The [Palomar submission snapshot](https://github.com/yingqi-z20/congruent-polygon-dissections/tree/5b7b0d70c8bed9accc2fa10fe96648650fafbba4) and its [public workflow](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/52539934382) are separate from the archived Lean replay. The submission timed out without certification. See the [audit](VERIFICATION.md) for the scope of recomputation, including [20 local checks in Z3](audit/nineteen_smt.py) for the 19-gon. Run `python3 -B audit/records.py` and `python3 -B audit/progress.py` with Python 3.10 or later to check the records. Most prose is in Chinese.

## Prime-sided polygons

**[Generalized conjecture by yingqi-z20](CONJECTURE.md).** For every prime $p\ge 5$, the only possible numbers of congruent parts below $p$ for a regular $p$-gon are $1,2,4$. Equivalently, no dissection exists for any integer $k$ with $4<k<p$, even allowing reflections, holes and disconnected parts.

The original five-part conjecture is the case $k=5$. The smallest new case asks whether a regular heptagon can be divided into six congruent parts. It remains open. The [conjecture page](CONJECTURE.md) relates both statements to earlier public questions.

[New restrictions](five/prime/README.md) cover rotation-related tiles for primes $p\ge11$ and one common-centre branch for $p\ge23$. Neither the 23-gon nor the 29-gon has a complete proof. The [six-part heptagon problem](heptagon6/README.md) remains open.

The [30 December supplements](https://github.com/yingqi-z20/congruent-polygon-dissections/releases/tag/progress-2026-12-30) contain standalone bundles for the five positive cases and the nonagon, the octagon two-column trees and their checksums. To restore the five grids and 117 trees in a checkout, run `python3 -B audit/supplements.py --install five-positive.zip octagon-ten-trees.zip` with the two downloads.

[The previous release](https://github.com/yingqi-z20/congruent-polygon-dissections/releases/tag/five-17-2026-12-29) includes a heptadecagon replay bundle, a reviewed heptagon proof archive and two PDFs. [Download the previous supplements](https://github.com/yingqi-z20/congruent-polygon-dissections/releases/tag/five-2026-12-29) for the undecagon and tridecagon subdivision trees and an alternative compact heptagon certificate. All Lean sources for the main heptagon proof are in the repository.

## Constructions and case counts

![A regular decagon and a regular dodecagon. Every color in a drawing is one tile.](concrete/fourteen.svg)

Both examples have **14 tiles**. The [decagon](concrete/10-14/README.md) and [dodecagon](concrete/12-14/README.md) come with exact coordinates and two coverage checks. [Download the project](https://github.com/yingqi-z20/congruent-polygon-dissections/archive/refs/heads/main.zip) and open `题表.html` for the table, or `concrete/sector_examples/index.html` for [12 new illustrations](concrete/sector_examples/README.md) with exportable coordinates. The illustrations instantiate two previously described families.

Of 542 unknown cells in the [frozen baseline](baseline/README.md), this project has 33 positive cases, one formal impossibility theorem, three impossibility manuscripts and 505 cases still on its own work list. Among those 505 cases, the [upstream table](baseline/README.md) flags 97 possible constructions and cites our preliminary 19-gon argument. All await review. The [35 positive cases](baseline/proofs.csv) include two outside the table. The 33 existence arguments rely on mathematics beyond the finite checks, including [rounding on infinite graphs](families/整数化.md). The [equilateral triangle with seven parts](triangle7/交接.md) and [decidability for general inputs](decidability/README.md) remain open.

Adaptations of [RegThree](https://github.com/dtq1997/polygon-dissection/tree/cca097a75c1275f8a2d561c9a6cfe4070d8b05ca/RegThree) retain their [attribution](heptagon5/formal/NOTICE) and [Apache 2.0 license](heptagon5/formal/LICENSE). Multiple OpenAI Codex agents contributed to exploration, drafting and review. The hosting account does not designate a personal author. This research has not undergone peer review. No priority claim is made. Please cite the commit, file and evidence type. [Corrections and earlier sources](https://github.com/yingqi-z20/congruent-polygon-dissections/issues) are welcome.
