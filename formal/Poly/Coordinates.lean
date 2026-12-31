module

public import Poly.WindingSound
public import Poly.Coordinates.N10
public import Poly.Coordinates.N12
public import Poly.Euclidean

@[expose] public section

/-! Two explicit fourteen-piece dissections, including the vertices of each
prototype and a proof of coverage and disjointness inside the prototypes. -/

namespace Poly
open Winding Set

theorem decagon_fourteen : Splits 10 14 := N10.verified.splits

theorem decagon_fourteen_admits : Admits 10 14 :=
  (splits_iff_admits (by decide : 0 < 10)).mp decagon_fourteen

theorem decagon_fourteen_triangles :
    ∃ (E : Dissection 10 14) (C : Fin 1039 → Set ℂ), Tiling E.P C ∧
      ∀ i, (interior (C i)).Nonempty ∧ ∃ x y z : ℂ, C i = convexHull ℝ {x,y,z} :=
  N10.verified.splits_triangles

theorem dodecagon_fourteen : Splits 12 14 := N12.verified.splits

theorem dodecagon_fourteen_admits : Admits 12 14 :=
  (splits_iff_admits (by decide : 0 < 12)).mp dodecagon_fourteen

theorem dodecagon_fourteen_triangles :
    ∃ (E : Dissection 12 14) (C : Fin 1020 → Set ℂ), Tiling E.P C ∧
      ∀ i, (interior (C i)).Nonempty ∧ ∃ x y z : ℂ, C i = convexHull ℝ {x,y,z} :=
  N12.verified.splits_triangles

end Poly
