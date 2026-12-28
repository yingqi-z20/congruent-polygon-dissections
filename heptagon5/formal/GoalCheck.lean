import Hepta

/- The target with the geometric data written out, independent of the aliases
   Five, Dissects, Polygonal, polygon, vertex, and Plane. -/

open Set
open scoped Matrix

example : ¬ ∃ P : Set (EuclideanSpace ℝ (Fin 2)),
    ∃ f : Fin 5 → (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)),
      (∃ polys : List (List (EuclideanSpace ℝ (Fin 2))), polys ≠ [] ∧
        (∀ poly ∈ polys, 3 ≤ poly.length ∧
          IsClosed (convexHull ℝ {p | p ∈ poly}) ∧
          (interior (convexHull ℝ {p | p ∈ poly})).Nonempty) ∧
        P = ⋃ poly ∈ polys, convexHull ℝ {p | p ∈ poly}) ∧
      (⋃ i, f i '' P) = convexHull ℝ (Set.range (fun i : Fin 7 =>
        (!₂[Real.cos (2 * Real.pi * (i.val : ℝ) / 7),
            Real.sin (2 * Real.pi * (i.val : ℝ) / 7)] : EuclideanSpace ℝ (Fin 2)))) ∧
      Pairwise fun i j => Disjoint (interior (f i '' P)) (interior (f j '' P)) :=
  Hepta.not_five

#check Hepta.not_five
#print Hepta.not_five
#print axioms Hepta.not_five
