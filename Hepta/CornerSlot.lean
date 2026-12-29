module
public import Hepta.CornerDepth

@[expose] public section
noncomputable section
namespace Hepta.Q42
open Complex
open scoped ComplexConjugate

open Set
variable {ρ x y : ℂ}

def slot (ρ x : ℂ) (i : Fin 7) : Prop :=
  ρ^(6*i.val)*x = 1 ∨ (ρ^3).re < (ρ^(6*i.val+3)*x).re

namespace Compass
variable (h : Compass ρ)
include h

theorem slot_exists (hx : ‖x‖=1) : ∃ i, slot ρ x i := by
  by_cases he : x ∈ frame 7 1
  · obtain ⟨i,hi,hh⟩ := h.seventh.eq_pow_of_pow_eq_one (show (x⁻¹)^7=1 by
      rw [inv_pow,unit_crown he hx,inv_one])
    refine ⟨⟨i,hi⟩,.inl ?_⟩
    rw [pow_mul,hh,inv_mul_cancel₀ (norm_ne_zero_iff.mp (by rw [hx];exact one_ne_zero))]
  by_contra! hn
  exact he (h.enclose fun i => le_of_not_gt fun hh => hn i (.inr hh))

theorem short (hx : ‖x‖=1) (hy : ‖y‖=1)
    (ha : (ρ^3).re ≤ x.re) (hb : (ρ^3).re < y.re) : ‖x-y‖ < 2*|(ρ^3).im| := by
  have he : 2*(ρ^3).re < ‖x+y‖ :=
    lt_of_lt_of_le (by rw [add_re]; linarith) (re_le_norm _)
  have hp := pow_lt_pow_left₀ he (mul_nonneg (by norm_num) h.halfbounds.1.le) (by decide : 2≠0)
  have hs := sq_norm_sub_sq_re (ρ^3)
  rw [h.un] at hs
  have ha' := normSq_add x y
  have hb' := normSq_sub x y
  simp only [← Complex.sq_norm,hx,hy] at ha' hb'
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow,sq_abs]
  linarith only [ha',hb',hp,hs]

theorem same_slot (hx : ‖x‖=1) (hy : ‖y‖=1) {i : Fin 7}
    (ha : slot ρ x i) (hb : slot ρ y i) : ‖x-y‖ < 2*|(ρ^3).im| := by
  let t := ρ^(6*i.val+3)
  have ht : ‖t‖=1 := h.un _
  have hn (z : ℂ) (hz : ‖z‖=1) : ‖t*z‖=1 := by rw [norm_mul,ht,hz,mul_one]
  have hh (z : ℂ) (hz : ρ^(6*i.val)*z=1) : t*z=ρ^3 := by
    rw [show t=ρ^3*ρ^(6*i.val) by rw [← pow_add,Nat.add_comm],mul_assoc,hz,mul_one]
  have h₁ : ‖x-y‖ = ‖t*x-t*y‖ := by rw [← mul_sub,norm_mul,ht,one_mul]
  rw [h₁]
  rcases ha with he|he <;> rcases hb with hf|hf
  · rw [hh _ he,hh _ hf,sub_self,norm_zero];exact mul_pos (by norm_num) h.sine
  · exact h.short (hn _ hx) (hn _ hy) (by rw [hh _ he]) hf
  · rw [norm_sub_rev];exact h.short (hn _ hy) (hn _ hx) (by rw [hh _ hf]) he
  exact h.short (hn _ hx) (hn _ hy) he.le hf

end Compass
end Hepta.Q42

