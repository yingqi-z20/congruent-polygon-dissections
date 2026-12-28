module
public import Hepta.ScreenBan

@[expose] public section
noncomputable section
namespace Hepta.Q42
open Complex
open scoped ComplexConjugate

open Set
variable {ρ x y : ℂ}


namespace Compass
variable (h : Compass ρ)
include h

theorem wheel_size {z : ℂ} {n : ℕ} (hn : 0<n) (hz : z≠0)
    (hp : ∀ d : Circle, d^n=1 → 1+((d:ℂ)-1)*z ∈ frame 7 1) : n ≤ 7 := by
  let : NeZero n := ⟨hn.ne'⟩
  choose f hf using fun i : Cycle n => h.slot_exists (Circle.norm_coe i.val)
  have hi : Function.Injective f := by
    intro i j he
    by_contra hw
    have ha := h.same_slot (Circle.norm_coe i.val) (Circle.norm_coe j.val) (hf i)
      (he.symm ▸ hf j)
    have hx : (i.val:ℂ)≠j.val := fun e => hw (Subtype.ext (Circle.ext e))
    let t := ((j.val:ℂ)⁻¹-(i.val:ℂ)⁻¹)*z
    have ht : t ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (inv_injective.ne hx.symm)) hz
    apply ha.not_ge
    refine h.arc_separate (Circle.norm_coe _) (Circle.norm_coe _) ht ?_ ?_
    · have hb := hp (i.val/j.val) (by rw [div_pow,Cycle.powers,Cycle.powers,div_one])
      unfold t
      rwa [← mul_assoc,mul_sub,mul_inv_cancel₀ (Circle.coe_ne_zero _),← div_eq_mul_inv,
        ← Circle.coe_div]
    have hb := hp (j.val/i.val) (by rw [div_pow,Cycle.powers,Cycle.powers,div_one])
    unfold t
    rwa [← neg_mul,neg_sub,← mul_assoc,mul_sub,mul_inv_cancel₀ (Circle.coe_ne_zero _),
      ← div_eq_mul_inv,← Circle.coe_div]
  simpa using Fintype.card_le_of_injective _ hi

theorem wheel_angle {z : ℂ} (hz : z≠0) {d : Circle} (hd : d≠1)
    (hp : 1+((d:ℂ)-1)*z ∈ frame 7 1) :
    ((d:ℂ)*(z/conj z)).re ≤ (ρ^6).re := by
  let u := ((d:ℂ)-1)*z
  have hn : u≠0 := mul_ne_zero (sub_ne_zero.mpr (by
    rw [← Circle.coe_one];exact Circle.coe_injective.ne hd)) hz
  have he : u^2 = -(d:ℂ)*(z/conj z)*(normSq u:ℂ) := by
    rw [← mul_conj,show u=((d:ℂ)-1)*z from rfl,map_mul,map_sub,map_one,
      ← inv_eq_conj (Circle.norm_coe d)]
    have h₀ := Circle.coe_ne_zero d
    have h₁ := (map_ne_zero conj).mpr hz
    field_simp
    ring
  have hu : (u^2).re = -((d:ℂ)*(z/conj z)).re*normSq u := by
    rw [he,neg_mul,neg_mul,neg_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,neg_mul]
  have hw : (ρ^6).re = 1-2*(ρ^3).im^2 := by
    have ht := sq_norm_sub_sq_re (ρ^3)
    rw [h.un] at ht
    rw [show ρ^6=ρ^3*ρ^3 by rw [← pow_add],mul_re]
    linarith
  have hd' := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (h.depth hp) 2
  change (|(ρ^3).im| * ‖u‖)^2 ≤ (-u.re)^2 at hd'
  rw [mul_pow,sq_abs,Complex.sq_norm,neg_sq] at hd'
  have hs := sq_norm_sub_sq_re u
  rw [Complex.sq_norm] at hs
  rw [pow_two,mul_re] at hu
  rw [hw]
  apply le_of_mul_le_mul_right _ (normSq_pos.mpr hn)
  linarith only [hu,hs,hd']

end Compass
end Hepta.Q42

