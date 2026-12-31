module

public import Poly.CommonBasic
public import Poly.DiameterBasic

@[expose] public section

/-! The rigid-motion reduction for dissections retaining the diameter.
A pair of distinct vertices common to two placements already suffices for
the two-coset alternative. The common diameter supplies such a pair. -/

noncomputable section
namespace Poly
open Hepta Set Complex
open scoped ComplexConjugate

variable {n k : ℕ} {x y z : ℂ}

/-- Each end of a diameter of the polygon is a vertex. -/
theorem diam_corners (hn : 0 < n) (hx : x ∈ frame n 1) (hy : y ∈ frame n 1)
    (hd : dist x y = Metric.diam (frame n 1)) : x ∈ crown n 1 ∧ y ∈ crown n 1 := by
  constructor
  · apply distance_crown hn y hx
    intro w hw
    rw [← dist_eq_norm, ← dist_eq_norm, hd]
    exact Metric.dist_le_diam_of_mem (frame_bounded hn) (subset_convexHull ℝ _ hw) hy
  · apply distance_crown hn x hy
    intro w hw
    rw [← dist_eq_norm, ← dist_eq_norm, dist_comm y x, hd]
    exact Metric.dist_le_diam_of_mem (frame_bounded hn) (subset_convexHull ℝ _ hw) hx

/-- Two unit circles with distinct centres on the unit circle meet only at
zero and at the sum of their centres. This includes antipodal centres. -/
theorem two_unit_circles (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hne : x ≠ y)
    (hu : ‖x - z‖ = 1) (hv : ‖y - z‖ = 1) : z = 0 ∨ z = x + y := by
  have eqn (a : ℂ) (ha : ‖a‖ = 1) (hd : ‖a - z‖ = 1) :
      (a - z) * a * conj z + z = 0 := by
    have h₁ : a * conj a = 1 := by rw [mul_conj, ← Complex.sq_norm, ha]; simp
    have h₂ : (a - z) * conj (a - z) = 1 := by
      rw [mul_conj, ← Complex.sq_norm, hd]
      simp
    rw [map_sub] at h₂
    linear_combination (a - z) * h₁ - a * h₂
  have he : (x - y) * ((x + y - z) * conj z) = 0 := by
    linear_combination eqn x hx hu - eqn y hy hv
  rcases mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hne)) with e | e
  · exact .inr (sub_eq_zero.mp e).symm
  · exact .inl ((map_eq_zero_iff _ (starRingEnd ℂ).injective).mp e)

/-- The half-turn around the midpoint of the chord with ends x and y. -/
def chordTurn (x y : ℂ) : Iso := IsometryEquiv.subLeft (x + y)

@[simp] theorem chordTurn_apply (x y z : ℂ) : chordTurn x y z = x + y - z := rfl

/-- Either the placement is a symmetry about the origin or it becomes
such a symmetry after precomposition with the specified half-turn. -/
def ChordPlacement (n : ℕ) (x y : ℂ) (g : Iso) : Prop :=
  (g 0 = 0 ∧ g '' frame n 1 = frame n 1) ∨
  (g (x + y) = 0 ∧ (chordTurn x y |>.trans g) '' frame n 1 = frame n 1)

theorem chord_placement (hn : 0 < n) (g : Iso) (hx : x ∈ crown n 1) (hy : y ∈ crown n 1)
    (hne : x ≠ y) (hu : g x ∈ crown n 1) (hv : g y ∈ crown n 1) :
    ChordPlacement n x y g := by
  have hunit {a : ℂ} (ha : g a ∈ crown n 1) : ‖a - g.symm 0‖ = 1 := by
    rw [← dist_eq_norm, ← g.dist_eq, g.apply_symm_apply, dist_zero_right]
    exact crown_unit hn norm_one ha
  rcases two_unit_circles (crown_unit hn norm_one hx) (crown_unit hn norm_one hy) hne
      (hunit hu) (hunit hv) with e | e
  · have h₀ := (g.symm_apply_eq.mp e).symm
    exact .inl ⟨h₀, crown_motion hn g h₀ hx hu⟩
  · have h₀ := (g.symm_apply_eq.mp e).symm
    refine .inr ⟨h₀, crown_motion hn _ ?_ hx ?_⟩
    · simpa using h₀
    · simpa using hv

/-- An explicit affine normal form. In the second branch the translation
is the sum of the two image vertices, and the linear part is negated. -/
theorem chord_affine (hn : 0 < n) (g : Iso) (hx : x ∈ crown n 1) (hy : y ∈ crown n 1)
    (hne : x ≠ y) (hu : g x ∈ crown n 1) (hv : g y ∈ crown n 1) :
    ∃ (u : Circle) (b : Bool), (u : ℂ) ∈ crown n 1 ∧
      ((∀ w : ℂ, g w = u * (if b then conj w else w)) ∨
       (∀ w : ℂ, g w = (g x + g y) - u * (if b then conj w else w))) := by
  rcases chord_placement hn g hx hy hne hu hv with ⟨h₀, _⟩ | ⟨h₀, _⟩
  · obtain ⟨u, b, hr, he⟩ := crown_form hn g h₀ hx hu
    exact ⟨u, b, hr, .inl he⟩
  · let h := (chordTurn x y).trans g
    obtain ⟨u, b, hr, he⟩ := crown_form hn h (by simpa [h] using h₀) hx (by simpa [h] using hv)
    have expr (w : ℂ) : g w = u * (if b then conj (x + y - w) else x + y - w) := by
      simpa [h] using he (x + y - w)
    refine ⟨u, b, hr, .inr fun w => ?_⟩
    rw [expr w, expr x, expr y]
    cases b <;> simp <;> ring

namespace Dissection

variable (D : Dissection n k)

/-- Choose a single pair of vertices of one piece. All relative placements
map them to vertices, are in the two stated cosets, and have integral
combinations of vertices as translations in their affine normal form. -/
theorem diameter_placements (hn : 1 < n) (hd : Metric.diam D.P = Metric.diam (frame n 1))
    (i : Fin k) : ∃ x ∈ D.part i, ∃ y ∈ D.part i, x ≠ y ∧ dist x y = Metric.diam (frame n 1) ∧
      x ∈ crown n 1 ∧ y ∈ crown n 1 ∧ ∀ j : Fin k,
      D.rel i j x ∈ crown n 1 ∧ D.rel i j y ∈ crown n 1 ∧
      ChordPlacement n x y (D.rel i j) ∧
      ∃ (u : Circle) (b : Bool), (u : ℂ) ∈ crown n 1 ∧
        ((∀ w : ℂ, D.rel i j w = u * (if b then conj w else w)) ∨
         (∀ w : ℂ, D.rel i j w = (D.rel i j x + D.rel i j y) - u * (if b then conj w else w))) := by
  have hn' : 0 < n := by omega
  obtain ⟨x, hx, y, hy, hxy⟩ := D.part_diam_pair hn' i
  rw [hd] at hxy
  have hne := dist_pos.mp (hxy.symm ▸ frame_diam_pos hn : 0 < dist x y)
  obtain ⟨hu, hv⟩ := diam_corners hn' (D.sub i hx) (D.sub i hy) hxy
  refine ⟨x, hx, y, hy, hne, hxy, hu, hv, fun j => ?_⟩
  have hm : MapsTo (D.rel i j) (D.part i) (frame n 1) := by
    intro z hz
    apply D.sub j
    rw [← D.rel_part i j]
    exact mem_image_of_mem _ hz
  obtain ⟨hu', hv'⟩ := diam_corners hn' (hm hx) (hm hy) ((D.rel i j).dist_eq x y |>.trans hxy)
  exact ⟨hu', hv', chord_placement hn' _ hu hv hne hu' hv', chord_affine hn' _ hu hv hne hu' hv'⟩

end Dissection
end Poly
