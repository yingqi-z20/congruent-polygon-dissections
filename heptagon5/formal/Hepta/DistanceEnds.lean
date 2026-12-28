module
public import Hepta.HighGate

@[expose] public section
noncomputable section
namespace Hepta.Q42
open Complex
open scoped ComplexConjugate

open Set
variable {ρ x y : ℂ}


/-- A maximum of squared distance on a finite convex hull must occur in the
    original set. A supporting linear functional suffices here. -/
theorem distance_crown (p : ℂ) (hx : x∈frame 7 1)
    (he : ∀ z∈crown 7 1, ‖z-p‖ ≤ ‖x-p‖) : x∈crown 7 1 := by
  let f := reCLM.toLinearMap.comp (LinearMap.mulRight ℝ (conj (x-p)))
  obtain ⟨z,hz,h⟩ := maximize hx f
  have ht := sub_le_sub h (le_refl (f p))
  rw [← f.map_sub,← f.map_sub] at ht
  change ((x-p)*conj (x-p)).re ≤ ((z-p)*conj (x-p)).re at ht
  rw [mul_conj,ofReal_re] at ht
  have hd := pow_le_pow_left₀ (norm_nonneg _) (he _ hz) 2
  rw [Complex.sq_norm,Complex.sq_norm] at hd
  have hq : normSq (z-p-(x-p))=0 := by
    apply le_antisymm _ (normSq_nonneg _)
    rw [normSq_sub]
    linarith
  have hh := sub_eq_zero.mp (normSq_eq_zero.mp hq)
  rwa [← show z=x by linear_combination hh]

theorem unit_crown (hx : x∈frame 7 1) (he : ‖x‖=1) : x^7=1 := by
  have hm := distance_crown 0 hx (fun z hz => by
    rw [sub_zero,sub_zero,he];exact (crown_unit (by decide) (norm_one : ‖(1:ℂ)‖=1) hz).le)
  exact (show x^7=1^7 from hm).trans (one_pow _)

theorem crown_re (hx : x∈crown 7 1) : x.re ≤ 1 :=
  (re_le_norm x).trans_eq (crown_unit (by decide) (norm_one : ‖(1:ℂ)‖=1) hx)

theorem distance_side (hx : x∈crown 7 1) (hy : y∈crown 7 1) (c : ℝ) :
    ‖x-c‖ ≤ ‖y-c‖ ↔ y.re*c ≤ x.re*c := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),Complex.sq_norm,Complex.sq_norm,
    normSq_sub,normSq_sub,←Complex.sq_norm x,←Complex.sq_norm y,
    crown_unit (by decide) (norm_one : ‖(1:ℂ)‖=1) hx,
    crown_unit (by decide) (norm_one : ‖(1:ℂ)‖=1) hy,conj_ofReal,
    mul_re,mul_re,ofReal_im,ofReal_re,mul_zero,mul_zero,sub_zero,sub_zero]
  constructor <;> intro h <;> linarith

theorem same_side (hx : x∈crown 7 1) (hy : y∈crown 7 1) (he : x.re=y.re) :
    x=y ∨ x=conj y := by
  have hh : normSq x = normSq y := by
    rw [← Complex.sq_norm,← Complex.sq_norm,crown_unit (by decide) (norm_one : ‖(1:ℂ)‖=1) hx,
      crown_unit (by decide) (norm_one : ‖(1:ℂ)‖=1) hy]
  rw [normSq_apply,normSq_apply,he,add_right_inj] at hh
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa only [sq] using hh : x.im^2=y.im^2)
    with h|h
  · exact .inl (Complex.ext he h)
  exact .inr (Complex.ext he h)

end Hepta.Q42

