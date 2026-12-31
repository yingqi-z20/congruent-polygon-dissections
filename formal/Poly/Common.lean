module

public import Poly.CommonBisect
public import Poly.Fundamental

@[expose] public section

/-! The two-piece part of the common-point classification. -/

noncomputable section
namespace Poly
open Set Hepta Complex Common
open scoped ComplexConjugate
variable {n : ℕ} {d : ℂ}

/-- The line through d and the origin is a mirror axis exactly when the
multiplier of its reflection is an nth root of unity. -/
theorem mirror_axis_iff (hn : 0 < n) (hd : d ≠ 0) :
    axis d hd '' frame n 1 = frame n 1 ↔ (d / conj d)^n = 1 := by
  have h1 : (1 : ℂ) ∈ crown n 1 := rfl
  constructor
  · intro h
    have hm : axis d hd 1 ∈ frame n 1 := image_subset_iff.mp h.subset (subset_convexHull ℝ _ h1)
    have hu : ‖axis d hd 1‖ = 1 := by
      rw [← dist_zero_right, ← axis_zero hd, IsometryEquiv.dist_eq, dist_zero_right, norm_one]
    simpa [axis_apply, crown] using unit_crown hn hm hu
  · intro h
    apply crown_motion hn _ (axis_zero hd) h1
    simpa [axis_apply, crown] using h

/-- Any mirror axis is realizable with the first placement the identity. -/
theorem bisect_axis (hn : 3 ≤ n) (hd : d ≠ 0) (hu : (d / conj d)^n = 1) :
    ∃ D : Dissection n 2, D.f 0 = IsometryEquiv.refl ℂ ∧ D.f 1 = axis d hd :=
  bisect_cell (by omega) hd hu (Fundamental.triangle_cell hn) (Fundamental.full_tiling hn)

/-- A point d, inside or outside the polygon, is the common image of a
prototype point in a two-piece dissection precisely when d lies on a
mirror axis. The origin is handled separately to avoid division by zero. -/
theorem common_two_iff (hn : 3 ≤ n) (d : ℂ) :
    (∃ (D : Dissection n 2) (x : ℂ), ∀ i, D.f i x = d) ↔
      d = 0 ∨ (d / conj d)^n = 1 := by
  constructor
  · rintro ⟨D, x, h⟩
    by_cases hd : d = 0
    · exact Or.inl hd
    exact Or.inr (D.common_reflection hn hd h (show (0 : Fin 2) ≠ 1 by decide)).2.2
  · rintro (rfl | hu)
    · obtain ⟨D, h₀, h₁⟩ := bisect_axis hn (one_ne_zero : (1 : ℂ) ≠ 0) (by simp)
      refine ⟨D, 0, fun i => ?_⟩
      fin_cases i
      · change D.f 0 0 = 0
        rw [h₀]; rfl
      · change D.f 1 0 = 0
        rw [h₁, axis_zero]
    · have hd : d ≠ 0 := by
        rintro rfl
        simp [zero_pow (by omega : n ≠ 0)] at hu
      obtain ⟨D, h₀, h₁⟩ := bisect_axis hn hd hu
      refine ⟨D, d, fun i => ?_⟩
      fin_cases i
      · change D.f 0 d = d
        rw [h₀]; rfl
      · change D.f 1 d = d
        rw [h₁, axis_self]

end Poly
