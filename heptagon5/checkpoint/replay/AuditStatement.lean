/- This file imports only Mathlib.  No imports from the proof project.
   n is the number of vertices, k the number of congruent pieces. -/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Combination

open Set
open scoped Matrix

namespace HeptagonReference

/-- A statement to compare with the *type* of the theorem, before using the proof. -/
def impossible (n k : ℕ) : Prop :=
  ¬ ∃ P : Set (EuclideanSpace ℝ (Fin 2)),
    ∃ f : Fin k → (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)),
      (∃ polys : List (List (EuclideanSpace ℝ (Fin 2))), polys ≠ [] ∧
        (∀ poly ∈ polys, 3 ≤ poly.length ∧
          IsClosed (convexHull ℝ {p | p ∈ poly}) ∧
          (interior (convexHull ℝ {p | p ∈ poly})).Nonempty) ∧
        P = ⋃ poly ∈ polys, convexHull ℝ {p | p ∈ poly}) ∧
      (⋃ i, f i '' P) = convexHull ℝ (Set.range (fun i : Fin n =>
        (!₂[Real.cos (2 * Real.pi * (i.val : ℝ) / n),
            Real.sin (2 * Real.pi * (i.val : ℝ) / n)] : EuclideanSpace ℝ (Fin 2)))) ∧
      ∀ i j : Fin k, i ≠ j →
        Disjoint (interior (f i '' P)) (interior (f j '' P))

end HeptagonReference
