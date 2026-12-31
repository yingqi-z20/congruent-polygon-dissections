module

public import Rounding.ChamberCells
public import Rounding.View

@[expose] public section

/-! Passing from local selection on a dense set of generic points to
actual polygons. The isomorphism test is imposed on the raw labelled
finite neighbourhoods at the radius given by the rounding procedure. -/

noncomputable section
namespace Rounding.Chamber
open scoped Classical

variable {I : Type} [Finite I] {D : Set ℂ}
variable {d B C L : ℕ} {p : ℕ → Size}

/-- If finitely many affine comparisons determine each pointed neighbourhood
up to isomorphism, taking the closure of the selected set gives a finite
union of full-dimensional convex polygons. -/
theorem selection (F : I → (ℂ →ᵃ[ℝ] ℝ)) (hd : Dense D)
    (hreg : ∀ x ∈ D, ∀ i, F i ≠ 0 → F i x ≠ 0)
    (q : D → View.Query d B C) (h : ∀ x, (q x).A.Proper (q x).t L)
    (hL : B ≤ L) (hp : ∀ j < Cover.J B d, core B L + (p j).w ≤ outer B L)
    (hm : ∀ x y, (∀ i, 0 < F i x.val ↔ 0 < F i y.val) → (q x).Matches (q y) L)
    (hb : Bornology.IsBounded {x : ℂ | ∃ hx : x ∈ D, (q ⟨x,hx⟩).output L p = 1}) :
    let S := {x : ℂ | ∃ hx : x ∈ D, (q ⟨x,hx⟩).output L p = 1}
    (∃ K : Set (Set ℂ), K.Finite ∧
      (∀ C ∈ K, (∃ V : Set ℂ, V.Finite ∧ C = convexHull ℝ V) ∧ (interior C).Nonempty) ∧
      closure S = ⋃₀ K) ∧ closure S ∩ D = S ∧
        (S.Nonempty → (interior (closure S)).Nonempty) := by
  refine polygons F hd hreg ?_ hb ?_
  · rintro _ ⟨hx, _⟩
    exact hx
  · intro x hx y hy ht
    have heq := View.Query.output_eq (h ⟨x,hx⟩) (h ⟨y,hy⟩) hL hp (hm _ _ ht)
    exact ⟨fun ⟨_, hsel⟩ => ⟨hy, heq.symm.trans hsel⟩,
      fun ⟨_, hsel⟩ => ⟨hx, heq.trans hsel⟩⟩

end Rounding.Chamber
