/- Adapted from dtq1997/polygon-dissection, RegThree/Basic.lean
   revision cca097a75c1275f8a2d561c9a6cfe4070d8b05ca, Apache-2.0.
   Modified for Hepta. See ../NOTICE and ../LICENSE. -/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Convex.Combination

@[expose] public section

/-! Five congruent finite polygonal unions. No connectedness or orientation restriction. -/
noncomputable section
open Set
namespace Hepta

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def vertex (n : ℕ) (i : Fin n) : Plane :=
  !₂[Real.cos (2 * Real.pi * (i.val : ℝ) / n),
     Real.sin (2 * Real.pi * (i.val : ℝ) / n)]

def polygon (n : ℕ) : Set Plane := convexHull ℝ (Set.range (vertex n))

def Polygonal (P : Set Plane) : Prop :=
  ∃ polys : List (List Plane), polys ≠ [] ∧
    (∀ poly ∈ polys, 3 ≤ poly.length ∧
      IsClosed (convexHull ℝ {p | p ∈ poly}) ∧
      (interior (convexHull ℝ {p | p ∈ poly})).Nonempty) ∧
    P = ⋃ poly ∈ polys, convexHull ℝ {p | p ∈ poly}

def Dissects (T P : Set Plane) (f : Fin 5 → (Plane ≃ᵢ Plane)) : Prop :=
  Polygonal P ∧ (⋃ i, f i '' P) = T ∧
    Pairwise fun i j => Disjoint (interior (f i '' P)) (interior (f j '' P))

def Five (n : ℕ) : Prop :=
  ∃ P : Set Plane, ∃ f : Fin 5 → (Plane ≃ᵢ Plane), Dissects (polygon n) P f

end Hepta
