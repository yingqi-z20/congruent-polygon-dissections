module
public import Hepta.DualAll

open Set
open scoped Matrix

/-- The regular heptagon inscribed in the unit circle cannot be covered by
five isometric copies of a single polygonal set with pairwise disjoint
interiors. Each tile is a nonempty finite union of closed convex hulls of
finite point sets with nonempty interior. Copies may share boundary points.
Each isometry acts on the entire tile and may reverse orientation. -/
public theorem Hepta.no_five_congruent_polygonal_tiles :
    ¬ ∃ P : Set (EuclideanSpace ℝ (Fin 2)),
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
