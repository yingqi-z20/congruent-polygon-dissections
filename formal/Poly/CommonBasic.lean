module

public import Poly.Basic

@[expose] public section

/-! Distance maximizers and symmetries of the closed regular polygon. The
support functional argument generalizes `Hepta.Q42.distance_crown` and
`Hepta.Q42.maximize` from seven sides to every positive number of sides. -/

noncomputable section
namespace Poly
open Hepta Set Complex
open scoped ComplexConjugate
variable {n : ℕ} {x y : ℂ}

/-- A maximum of distance from a given point can occur only at a vertex. -/
theorem distance_crown (_hn : 0 < n) (p : ℂ) (hx : x ∈ frame n 1)
    (he : ∀ z ∈ crown n 1, ‖z - p‖ ≤ ‖x - p‖) : x ∈ crown n 1 := by
  let f := reCLM.toLinearMap.comp (LinearMap.mulRight ℝ (conj (x - p)))
  have hm : ∃ z ∈ crown n 1, f x ≤ f z := by
    by_contra! hall
    have hs : crown n 1 ⊆ {z | f z < f x} := hall
    exact (lt_irrefl (f x)) (convexHull_min hs (convex_halfSpace_lt f.isLinear _) hx)
  obtain ⟨z, hz, h⟩ := hm
  have ht := sub_le_sub h (le_refl (f p))
  rw [← f.map_sub, ← f.map_sub] at ht
  change ((x - p) * conj (x - p)).re ≤ ((z - p) * conj (x - p)).re at ht
  rw [mul_conj, ofReal_re] at ht
  have hd := pow_le_pow_left₀ (norm_nonneg _) (he _ hz) 2
  rw [Complex.sq_norm, Complex.sq_norm] at hd
  have hq : normSq (z - p - (x - p)) = 0 := by
    apply le_antisymm _ (normSq_nonneg _)
    rw [normSq_sub]
    linarith
  have hh := sub_eq_zero.mp (normSq_eq_zero.mp hq)
  rwa [← show z = x by linear_combination hh]

theorem unit_crown (hn : 0 < n) (hx : x ∈ frame n 1) (he : ‖x‖ = 1) :
    x ∈ crown n 1 := by
  apply distance_crown hn 0 hx
  intro z hz
  rw [sub_zero, sub_zero, he]
  exact (crown_unit hn (norm_one : ‖(1 : ℂ)‖ = 1) hz).le

/-- A motion about the centre sending one vertex to another has a root of unity
as its multiplier, also when it reverses orientation. -/
theorem crown_form (_hn : 0 < n) (g : Iso) (h0 : g 0 = 0)
    (hx : x ∈ crown n 1) (hg : g x ∈ crown n 1) :
    ∃ (u : Circle) (b : Bool), (u : ℂ) ∈ crown n 1 ∧
      ∀ z : ℂ, g z = u * (if b then conj z else z) := by
  obtain ⟨u, b, h⟩ := iso_form g
  simp only [h0, zero_add] at h
  refine ⟨u, b, ?_, h⟩
  change (g x)^n = 1^n at hg
  change x^n = 1^n at hx
  rw [h, mul_pow] at hg
  cases b <;> simpa [← map_pow, hx, crown] using hg

theorem crown_motion (hn : 0 < n) (g : Iso) (h0 : g 0 = 0)
    (hx : x ∈ crown n 1) (hg : g x ∈ crown n 1) :
    g '' frame n 1 = frame n 1 := by
  obtain ⟨u, b, hu, h⟩ := crown_form hn g h0 hx hg
  have hr : turn u (frame n 1) = frame n 1 := by
    rw [turn_frame, frame, frame]
    congr 1
    unfold crown
    simp only [show (u : ℂ)^n = 1^n from hu]
  cases b
  · simpa [turn, funext h] using hr
  · have hflip : turn u (Hepta.flip (frame n 1)) = frame n 1 := by rw [flip_frame, hr]
    simpa [turn, Hepta.flip, image_image, funext h] using hflip

end Poly
