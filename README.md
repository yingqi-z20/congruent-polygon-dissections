# A regular heptagon admits no dissection into five congruent polygonal tiles

**Yingqi Zhang** · [Statement](Challenge.lean) · [Proof](Solution.lean) · [Sources and methods](formalization.yaml)

Can five identical tiles fill a regular heptagon if one is allowed to turn tiles
over, cut holes in them, and even use disconnected tiles? For polygonal tiles
the answer is **no**. The result rules out the whole class at once, with no
bound on how many polygonal components a tile can have.

## Reading the statement

[Hepta.no_five_congruent_polygonal_tiles](Challenge.lean) uses the convex hull
of seven equally spaced points on the unit circle. A tile is a nonempty finite
union of closed convex hulls of finite point sets. Each hull must have
nonempty interior. The hulls within one tile may overlap. A placement moves the
entire tile by a single isometry of the Euclidean plane. All five images
together must equal the heptagon, and their interiors must be pairwise disjoint.
Shared boundaries are allowed. The theorem leaves dissections by arbitrary
sets and other numbers of tiles open here.

The [Solution](Solution.lean) applies [Hepta.not_five](Hepta/DualAll.lean)
directly. Lean checks the expanded statement against the [geometric
definitions](Hepta/Basic.lean) by definitional equality. The Challenge imports
only Mathlib. Its deliberate placeholder is absent from the Solution and the
proof library.

## Proof route

The geometric reduction forces two placements to be related by a symmetry of
the heptagon. In the rotation case, the [order constraints](Hepta/RotationOrder.lean)
lead to a [period-42 contradiction](Hepta/Exclude42.lean). In the reflection
case, the [reduction to relative order six](Hepta/NoHub.lean) leaves a
continuous family of potential placements. A [translation bound](Hepta/OffVertical.lean)
narrows the range. The [last reduction](Hepta/OffGoal.lean) splits the angular
parameter into 22 closed sectors. The [certificate checker](Hepta/PackedProof.lean)
proves that the integer calculations certify exclusions throughout the intervals.
[DualAll](Hepta/DualAll.lean) combines all sectors without an additional hypothesis.

This is the compact variant of the [same project's full proof](https://github.com/yingqi-z20/congruent-polygon-dissections/tree/20c253e6f6d43e15033f322436378116d00da147/heptagon5).
It uses projective reduction for order 28 and 1,362,753 terminal cases for the
last exclusion. The complete proof sources are here. The historical
[certificate supplement](https://github.com/yingqi-z20/congruent-polygon-dissections/releases/tag/five-2026-12-29)
is unnecessary for building this snapshot.

## Checking the proof

Use Lean 4.37.1 and the committed Mathlib revision. A clean build is
computationally intensive. The following commands build the proof and
print its axiom dependencies.

~~~sh
lake exe cache get
lake build Solution
printf 'import Solution\n#print axioms Hepta.no_five_congruent_polygonal_tiles\n' | lake env lean --stdin
~~~

The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
For an independent comparison on Linux with Bubblewrap installed, run
`lake comparator --config comparator.json` in a separate clean checkout.

### Parallel verification on GitHub

The [branch workflow](.github/workflows/palomar.yml) builds the common imports
once, distributes the remaining branches across 17 Ubuntu jobs and lets Lake
rehash and build the complete Solution. Each job has its own six-hour limit.
The [partition plan](.github/ci/plan.py) groups the 22 sectors and six
geometric results by estimated cost. Five large branches split again for replay.

The [comparison](.github/ci/Check.lean) runs Lake's statement and axiom checks
on the complete Challenge and Solution exports. It compares the declarations
in the branch exports with the full Solution. For each of 18 joining theorems,
it abstracts previously proved inputs as typed arguments. Substituting those
inputs back into the exported implication must recover the original theorem
type and proof term. Every declaration in the full export must be covered.

Each of the 22 branch exports and the additional export of joining implications
must pass both `leanchecker --from-export` and `con-ron --verified`. The final
job matches their SHA-256 digests to the comparison report. Build archives
and exports are retained for two days to support rerunning failed jobs.

This is a repository check. It relies on the partition and comparison code,
uses separate kernel runs and does not reproduce Palomar's isolation or
official registry decision. A push with `[palomar-preflight]` in the head
commit message selects the original pinned Palomar preflight instead.

## Credit and scope of review

The [earlier manuscript](https://github.com/yingqi-z20/congruent-polygon-dissections/tree/6268c958b1847d7534e9d963d622cc59166c8469/heptagon5)
was only partially formalized. This development proves the five-piece result.
It adapts definitions, geometric lemmas and endpoint methods from the
three-piece project [RegThree](https://github.com/dtq1997/polygon-dissection/tree/cca097a75c1275f8a2d561c9a6cfe4070d8b05ca/RegThree).
See [NOTICE](NOTICE) for the changes. This source snapshot is distributed under
[Apache-2.0](LICENSE).

Yingqi Zhang is the author and responsible maintainer. OpenAI Codex agents
contributed substantially to the mathematics, Lean implementation, certificates,
review and preparation of this submission. The checks were internal. The work
has not undergone independent human peer review. Priority is unknown.
