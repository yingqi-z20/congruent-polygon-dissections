module

public import Poly.TriSevenOne

@[expose] public section

/-! A cone comparison at the shifted apex. For an equal-radius
point g z in the cone, the square of the chord (g − 1) z gives
a linear upper bound on the projection of g z². -/
noncomputable section
namespace Poly.TriSeven
open Hepta Set Complex
open scoped ComplexConjugate

variable {u g z x : ℂ} {L : ℝ}

theorem cone_square (h : Third u) (hc : Cone u z x) :
    normSq (x-z) ≤ 2*((x-z)^2).re := by
  let p := x-z
  have hb : 0 ≤ B u p := by rw [show p = x-z from rfl,B_sub]; exact sub_nonneg.mpr hc.1
  have hd : 0 ≤ C u p := by rw [show p = x-z from rfl,C_sub]; exact sub_nonneg.mpr hc.2
  have he : normSq p = 2*p.re^2 - (p^2).re := by rw [normSq_apply,sq p,mul_re]; ring
  change normSq p ≤ 2*(p^2).re
  have hn : 4*p.re^2 - 3*normSq p = 4*B u p*C u p := by
    linear_combination -h.norm_coords p + 2*(p.re-B u p-C u p)*h.total p
  linarith [mul_nonneg hb hd]

theorem projected (h : Third u) (hg : ‖g‖ = 1) (hn : g ≠ 1) (hc : Cone u z (g*z)) :
    (g*z^2).re ≤ -normSq z/2 := by
  have hh := cone_square h hc
  have he : (g-1)^2 = -(normSq (g-1) : ℂ)*g := by
    rw [← mul_conj,map_sub,map_one]
    have ht : g*conj g = 1 := by rw [mul_conj,normSq_eq_norm_sq,hg,one_pow,ofReal_one]
    linear_combination (g-1)*ht
  rw [show g*z-z = (g-1)*z by ring,normSq_mul,mul_pow,he,mul_assoc,neg_mul,neg_re,
    re_ofReal_mul] at hh
  apply (mul_le_mul_iff_right₀ (normSq_pos.mpr (sub_ne_zero.mpr hn))).mp
  linarith

theorem projection_real {S : Finset ℂ} (h : Third u) (hs : 1 ∈ S) (hd : 3 ∣ S.card)
    (hz : ∑ g ∈ S, g = 0) (hg : ∀ g ∈ S, ‖g‖ = 1) (hc : ∀ g ∈ S, Cone u z (g*z)) :
    z.im = 0 := by
  classical
  have hn : 2 ≤ ((S.erase 1).card : ℝ) := by
    have hh := Finset.card_pos.mpr (show S.Nonempty from ⟨1,hs⟩)
    rw [Finset.card_erase_of_mem hs]
    exact_mod_cast (show 2 ≤ S.card - 1 from by omega)
  have ht := Finset.sum_le_card_nsmul (S.erase 1) (fun g => (g*z^2).re) (-normSq z/2)
    (fun g hh => projected h (hg g (Finset.mem_erase.mp hh).2) (Finset.mem_erase.mp hh).1
      (hc g (Finset.mem_erase.mp hh).2))
  have he := Finset.sum_erase_add S (fun g => (g*z^2).re) hs
  rw [← re_sum S,← Finset.sum_mul,hz,zero_mul,zero_re,one_mul,sq z,mul_re] at he
  rw [sq z,nsmul_eq_mul] at ht
  have hh := mul_le_mul_of_nonneg_right hn (normSq_nonneg z)
  rw [normSq_apply] at ht hh
  nlinarith

theorem disc (h : Third u) (ha : -L/2 ≤ x.re) (hb : -L/2 ≤ B u x) (hc : -L/2 ≤ C u x) :
    normSq x ≤ L^2 ∧ (normSq x = L^2 → x.re = L ∨ B u x = L ∨ C u x = L) := by
  have hs := h.total x
  have he : 3*(L^2 - normSq x) = 4*((x.re+L/2)*(B u x+L/2) +
      (B u x+L/2)*(C u x+L/2) + (C u x+L/2)*(x.re+L/2)) := by
    linear_combination -h.norm_coords x - (2*(x.re+B u x+C u x)+4*L)*hs
  have h₁ : 0 ≤ x.re+L/2 := by linarith
  have h₂ : 0 ≤ B u x+L/2 := by linarith
  have h₃ : 0 ≤ C u x+L/2 := by linarith
  have p₁ := mul_nonneg h₁ h₂
  have p₂ := mul_nonneg h₂ h₃
  have p₃ := mul_nonneg h₃ h₁
  refine ⟨by linarith,fun hn => ?_⟩
  have e₁ := mul_eq_zero.mp (show (x.re+L/2)*(B u x+L/2) = 0 by linarith)
  have e₂ := mul_eq_zero.mp (show (B u x+L/2)*(C u x+L/2) = 0 by linarith)
  have e₃ := mul_eq_zero.mp (show (C u x+L/2)*(x.re+L/2) = 0 by linarith)
  rcases e₁ with e₁|e₁
  · rcases e₂ with e₂|e₂
    · exact Or.inr (Or.inr (by linarith))
    · exact Or.inr (Or.inl (by linarith))
  · rcases e₃ with e₃|e₃
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inr (by linarith))

theorem disc_T (h : Third u) (hx : x ∈ T) :
    normSq x ≤ 1 ∧ (normSq x = 1 → x = 1 ∨ x = u ∨ x = u^2) := by
  obtain ⟨ha,hb,hc⟩ := (h.mem x).mp hx
  have hh := disc h ha hb hc
  rw [one_pow] at hh
  have he (y : ℂ) (hn : normSq y = 1) (hy : y.re = 1) : y = 1 := by
    apply sub_eq_zero.mp
    rw [← normSq_eq_zero,normSq_sub,hn,normSq_one,map_one,mul_one,hy]
    norm_num
  refine ⟨hh.1,fun hn => ?_⟩
  rcases hh.2 hn with ht|ht|ht
  · exact Or.inl (he x hn ht)
  · refine Or.inr (Or.inr (mul_left_cancel₀ h.ne ?_))
    rw [he _ ((rot_norm h.unit x).trans hn) ht,← pow_succ',h.cube]
  · refine Or.inr (Or.inl (mul_left_cancel₀ h.square.ne ?_))
    rw [he _ ((rot_norm h.square.unit x).trans hn) ht,← pow_succ,h.cube]

end Poly.TriSeven
