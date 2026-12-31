module

public import Poly.DirectSixRootsPerm

@[expose] public section

/-! Resolving the doubled fifth-root coefficient into its two summands. -/

noncomputable section
namespace Poly.DirectSix.Roots
open Hepta Complex
open scoped ComplexConjugate

variable {a b r x y : ℂ}

private theorem unit (h : ‖a‖=1) : a * conj a = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h]
  simp

/-- A unit vector can be a sum of two unit vectors only at a relative
angle of 120 degrees. The ordering of the two summands is immaterial. -/
theorem companions (ha : ‖a‖=1) (hb : ‖b‖=1) (hr : ‖r‖=1) (hs : a+b=r)
    (hxy : x+y=1) (hprod : x*y=1) :
    (a = r*x ∧ b = r*y) ∨ (a = r*y ∧ b = r*x) := by
  have hc := congrArg (conj : ℂ → ℂ) hs
  rw [map_add] at hc
  have he : a*b*conj r = r := by
    linear_combination -a*b*hc + b*unit ha + a*unit hb + hs
  have hm : a*b = r^2 := by linear_combination r*he - a*b*unit hr
  have hf : (a-r*x)*(a-r*y) = 0 := by
    linear_combination a*hs - hm - a*r*hxy + r^2*hprod
  rcases mul_eq_zero.mp hf with h|h
  · exact .inl ⟨sub_eq_zero.mp h,by linear_combination hs - h - r*hxy⟩
  · exact .inr ⟨sub_eq_zero.mp h,by linear_combination hs - h - r*hxy⟩

theorem root3_sum : root 3 + root 3 ^ 2 = -1 := by
  have h := (root_primitive (by decide : 0<3)).geom_sum_eq_zero (by decide)
  norm_num [Finset.sum_range_succ] at h
  linear_combination h

private theorem root5_eq : root 5 = root 30 ^ 6 := by
  rw [root_pow,root,Hepta.step,Hepta.step]
  congr 1
  ring

private theorem root30_pair : root 30 ^ 5 + root 30 ^ 25 = 1 := by
  have hη := root_primitive (by decide : 0<30)
  have h₅ : IsPrimitiveRoot (root 30 ^ 6) 5 := hη.pow (by decide) (by decide)
  have h := h₅.geom_sum_eq_zero (by decide)
  norm_num [Finset.sum_range_succ,← pow_mul] at h
  have he := sum_exceptional hη
  simp [Fin.sum_univ_succ,exponents] at he
  linear_combination he - h

theorem resolve_pattern {u : Fin 6 → ℂ} (hu : ∀ i, ‖u i‖=1) (e : Equiv.Perm (Fin 6))
    (he : ∀ i : Fin 6, i.val < 4 → u (e i) = (u (e 4) + u (e 5)) * root 5 ^ (i.val+1)) :
    ∃ (f : Equiv.Perm (Fin 6)) (r : ℂ), ∀ i, u (f i) = r * root 30 ^ exponents i := by
  let r := u (e 4) + u (e 5)
  have hr : ‖r‖=1 := by
    have h := hu (e 0)
    rw [he 0 (by decide),norm_mul,norm_pow,root,cis_norm,one_pow,mul_one] at h
    exact h
  have ha (i : Fin 6) (hi : i.val < 4) : u (e i) = r * root 30 ^ exponents i := by
    rw [he i hi,root5_eq,← pow_mul]
    rw [(by decide : ∀ i : Fin 6, i.val<4 → 6*(i.val+1)=exponents i) i hi]
  have hp : root 30 ^ 5 * root 30 ^ 25 = 1 := by
    rw [← pow_add]
    exact (root_primitive (by decide : 0<30)).pow_eq_one
  rcases companions (hu (e 4)) (hu (e 5)) hr rfl root30_pair hp with ⟨h₄,h₅⟩|⟨h₄,h₅⟩
  · refine ⟨e,r,fun i => ?_⟩
    by_cases hi : i.val < 4
    · exact ha i hi
    rcases (show i=4 ∨ i=5 by omega) with rfl|rfl
    · exact h₄
    · exact h₅
  · refine ⟨(Equiv.swap 4 5).trans e,r,fun i => ?_⟩
    rw [Equiv.trans_apply]
    by_cases hi : i.val < 4
    · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
      exact ha i hi
    rcases (show i=4 ∨ i=5 by omega) with rfl|rfl
    · rw [Equiv.swap_apply_left]
      exact h₅
    · rw [Equiv.swap_apply_right]
      exact h₄

end Poly.DirectSix.Roots
