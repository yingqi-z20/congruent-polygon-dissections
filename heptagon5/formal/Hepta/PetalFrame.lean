module
public import Hepta.PetalCover

@[expose] public section
noncomputable section
namespace Hepta.Petal
open Complex
open scoped ComplexConjugate


open Q42

def vertical (ρ : ℂ) := ρ^7-ρ^35

namespace Axis
variable {ρ : ℂ} (h : Compass ρ)
include h

theorem turn : ρ^21 = -1 := by
  have hs : (ρ^21)^2 = 1^2 := by rw [← pow_mul,show 21*2=42 by decide,h.prim.pow_eq_one,one_pow]
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_left
    (fun e => (by decide : ¬42 ∣ 21) (h.prim.dvd_of_pow_eq_one _ e))

theorem forward : ρ^35 = conj (ρ^7) := h.reverse 35 7 rfl

theorem opposed : ρ^14 - ρ^28 = vertical ρ := by
  have ha : ρ^28 = -ρ^7 := by rw [show 28=21+7 by decide,pow_add,turn h,neg_one_mul]
  have hb : ρ^35 = -ρ^14 := by rw [show 35=21+14 by decide,pow_add,turn h,neg_one_mul]
  rw [vertical,ha,hb]; ring

theorem re : (vertical ρ).re=0 := by simp only [vertical,forward h,sub_re,conj_re,sub_self]

theorem norm : 1 ≤ ‖vertical ρ‖ := by
  have hs : IsPrimitiveRoot (ρ^7) 6 := h.prim.pow (by decide) (by decide)
  have hv := sixth hs
  have he : ρ^35 = 1-ρ^7 := by
    rw [show 35=21+14 by decide,pow_add,turn h,neg_one_mul]
    linear_combination -hv
  have hr : vertical ρ ^ 2 = -3 := by
    rw [vertical,he]
    linear_combination 4*hv
  have ha := congrArg (fun z : ℂ => ‖z‖) hr
  simp only [norm_pow,norm_neg,Complex.norm_ofNat] at ha
  nlinarith [norm_nonneg (vertical ρ)]

theorem im : 1 ≤ |(vertical ρ).im| := by
  have he : (((vertical ρ).im:ℂ)*Complex.I) = vertical ρ := by
    apply Complex.ext <;> simp [re h]
  have hh := norm h
  rw [← he,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] at hh
  exact hh

theorem param {c : ℝ} {p : ℂ} (hc : |c|≤6) (hp : ‖p‖≤4) :
    ∃ t : Param, t.bounded ∧ c=t.c ∧ t.p ρ = p := by
  have hi := im h
  have hz : (vertical ρ).im ≠ 0 := abs_pos.mp (by linarith)
  refine ⟨⟨c,p.re,p.im/(vertical ρ).im⟩,⟨hc,(abs_re_le_norm p).trans hp,?_⟩,rfl,?_⟩
  · rw [abs_div]
    exact (div_le_self (abs_nonneg _) hi).trans ((abs_im_le_norm p).trans hp)
  · change (p.re:ℂ) + ((p.im/(vertical ρ).im:ℝ):ℂ) * vertical ρ = p
    apply Complex.ext
    · simp [mul_re,re h]
    · simp [mul_im,div_mul_cancel₀ _ hz]

end Axis
end Hepta.Petal
