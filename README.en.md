# Congruent dissections of regular polygons

[中文](README.md) · [Proof index](INDEX.md) · [Prior work](PRIOR-ART.md) · [Verification](VERIFICATION.md)

Can a regular $n$-gon be covered by $k$ isometric copies of a single finite union of closed polygonal regions with pairwise disjoint interiors? We allow holes, disconnected parts, shared boundaries and reflections. Each copy uses **one isometry for the whole part**.

![Regular decagon and dodecagon, each in fourteen congruent parts](concrete/fourteen.svg)

In each diagram, all fragments of a given color together form one part. Download either [decagon](https://raw.githubusercontent.com/yingqi-z20/congruent-polygon-dissections/main/concrete/10-14/index.html) or [dodecagon](https://raw.githubusercontent.com/yingqi-z20/congruent-polygon-dissections/main/concrete/12-14/index.html) as an HTML file and open it offline to inspect the motions.

| Sides | Parts | Evidence |
|---:|---:|---|
| 10 | 14 | [Coordinates and motions](concrete/10-14/README.md), 795 simple polygons per copy |
| 12 | 14 | [Coordinates and motions](concrete/12-14/README.md), 627 simple polygons per copy |
| 9 | 24 | [Existence argument](odd8/nine24/证明.md), rational flow on 10,522 cells and certified routes |
| 10 | 24 | [Existence argument](concrete/10-24/README.md), rational flow on 44,216 cells and certified routes |
| 15 | 40 | [Existence argument](odd8/fifteen40/证明.md), rational flow on 12,933 cells and a geometric routing argument |
| 21 | 56 | [Existence argument](odd8/twentyone56/证明.md), rational flow on 16,245 cells and a geometric routing argument |

Run `python3 verify.py explicit` from the repository root using Python 3.10+ with assertions enabled. The original verifiers check exact directional boundary cancellation. A [separate implementation](concrete/crosscheck.py) reconstructs the isometries, triangulates the prototypes and checks containment, non-overlap and total area using integer pairs in quadratic rings.

Run `python3 verify.py flows` for the finite checks in the last four rows. These arguments also require [a matching criterion](families/精确配平判据.md) and [local rounding of flows](families/整数化.md). They do not supply expanded prototype coordinates. The scripts do not prove these lemmas. The two 14-part constructions are independent of them.

The [frozen table](baseline/README.md) marked the first four pairs as unknown. The last two lie outside its range. We did not locate earlier solutions to these six instances in the materials reviewed. This limited search cannot establish priority. [The original discussion](https://chaoli.club/index.php/12478), [Tang's project](https://github.com/dtq1997/polygon-dissection) and [related constructions](https://github.com/4454aa/even-sided-regular-polygons-in-eight) are important antecedents.

Other manuscripts discuss [multiples of three for equilateral triangles](triangle_more/result/证明.md), [nonsquarefree counts for hexagons](hexagon/squares.zh.md), asymptotic ranges, obstructions and decidability. With a bound on the number of triangles in the prototype the test reduces to real algebraic feasibility. Enumerating this bound semidecides positive instances. **Decidability with just the two integers as input remains open in this project.** Results about variable regions or additional constraints concern different decision problems.

Research snapshot of 27 December 2026. Multiple OpenAI Codex agents developed the material. The host account is not a declaration of personal authorship. The manuscripts are primarily in Chinese, have not been peer reviewed and have not been formally verified. Please report earlier sources or errors in [Issues](https://github.com/yingqi-z20/congruent-polygon-dissections/issues) and cite the specific commit and file when referring to a result.
