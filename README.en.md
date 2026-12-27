# Congruent dissections of regular polygons

[中文](README.md) · [Illustrated guide in Chinese](output/pdf/正多边形等分研究导读.pdf) · [Case index](证明目录.md) · [Evidence and checks](VERIFICATION.md) · [Prior work](PRIOR-ART.md)

Can a regular $n$-gon be tiled by $k$ congruent copies of one set? A tile is a finite union of nondegenerate closed polygons. Holes and disconnected components are allowed. One plane isometry acts on the entire tile, including all its components. Reflections are allowed. The copies cover the polygon exactly and have pairwise disjoint interiors.

![A regular decagon and a regular dodecagon. In each drawing, every color is one tile.](concrete/fourteen.svg)

Both examples have **14 tiles**. The [decagon](concrete/10-14/README.md) and [dodecagon](concrete/12-14/README.md) come with exact coordinates and two independent coverage checks. [Download the repository](https://github.com/yingqi-z20/congruent-polygon-dissections/archive/refs/heads/main.zip) and open `题表.html` or `concrete/10-14/index.html` and `concrete/12-14/index.html` offline. Most manuscripts are in Chinese.

## Changes since the first public version

There are **24 additional existence arguments**, grouped by $n$ below. Bold counts use orientation-preserving placements alone.

| $n$ | New values of $k$ | $n$ | New values of $k$ |
|---:|---|---:|---|
| 9 | 21, 30 | 18 | **15**, 21, 22 |
| 14 | 18 | 20 | 18, **25**, 28 |
| 15 | 21, 25, 27 | 24 | 18, **20**, 22, 28, **30** |
| 16 | 20 | 30 | **16**, 18, **21**, 22, **25**, 27 |

The [first version](https://github.com/yingqi-z20/congruent-polygon-dissections/tree/3aafb5bdf28d62e597892eff96509c83c35f427c) already included $(9,24),(10,14),(10,24),(12,14),(15,40),(21,56)$. The [manifest](baseline/proofs.csv) now lists 30 positive cases. Two have explicit coordinates. The other 28 rely on finite certificates together with mathematical arguments, including [rounding on infinite graphs](families/整数化.md). All 56 positive-case scripts passed. The [independent arithmetic checks](audit/weights.csv) do not establish the rounding theorem.

- **Regular heptagon, five tiles.** A [computer-assisted manuscript](heptagon5/README.md) argues impossibility even with reflections. We rebuilt the Lean project and checked the axiom reports of 62 declarations. These cover parts of the reduction and conditional rank and nullity bounds. The full statement has no formal proof here. We replayed 18 reflection tasks, checked all 128 archived offset strips and recomputed six of them. The [rotation branch](seven/证明.md) was also rerun.
- **Equilateral triangle, seven tiles.** The manuscripts rule out all-direct placements and, separately, placements whose relative motions preserve the set of three unoriented side directions. The general case remains open.
- **Decision problem.** A [three-answer algorithm](decidability/每条对角线的例外上界.md) may return “undetermined”. The manuscript claims that only $O(N/\log N)$ inputs with $n+k=N$ fail to receive a positive answer. This includes negative answers. General decidability with input $n,k$ alone remains open.

The [baseline](baseline/README.md) covers 840 cells. Among its 542 unknowns, this project presents 28 positive cases and one impossibility argument, leaving 513 [open cells](未解问题.md) under this provisional classification. Two further positive cases lie outside the table. A prior [forum post](https://chaoli.club/index.php/12478) already mentions $(15,25)$ in connection with this project. No priority claim is made. Adaptations of [RegThree](https://github.com/dtq1997/polygon-dissection/tree/cca097a75c1275f8a2d561c9a6cfe4070d8b05ca/RegThree) are documented in [NOTICE](heptagon5/formal/NOTICE) with the [Apache 2.0 license](heptagon5/formal/LICENSE).

## Reproduction

Run from the repository root using Python 3.10 or later with assertions enabled. Omit the case numbers in the second command to rerun all 30 cases. See [verification](VERIFICATION.md) for additional dependencies and limits.

```sh
python3 -B verify.py explicit
python3 -B 复核.py 15,25 24,20
python3 -B audit/weights.py
```

Research snapshot dated 2026-12-27. Multiple OpenAI Codex agents contributed to exploration, writing and review. The hosting account is not a personal authorship attribution. These are unreviewed research drafts. Please cite the commit, file and kind of evidence. [Corrections and prior references](https://github.com/yingqi-z20/congruent-polygon-dissections/issues) are welcome.
