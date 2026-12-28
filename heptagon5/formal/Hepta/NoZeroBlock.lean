module
public import Hepta.ExcludeX42

/-! A zero block cannot supply the nonzero signed length of the mother.
No assumption on the order of the angular group is needed here. -/

@[expose] public section
noncomputable section
namespace Hepta.Diagram
open Gr Finset Rot
open scoped ComplexConjugate
variable {L : Layout 7} {g : Fin 5 → Placement} {m k : ℕ} (D : Diagram g m)

theorem block_eval (k) (b) :
    evalOne (block g (wave flat k) b) = D.sumAt k b * (D.origin b:ℂ)^k := by
  rw [block,map_sum,sumAt,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [eval_wave,← mul_pow]
  change _ = ((normCoeffs g D.origin i:ℂ) * _) ^ k
  rw [normCoeffs,mem_part.mp hi,← Circle.coe_mul,div_mul_cancel]

theorem double_seven (hg : L.realizes g) (ho : Odd k) : ¬D.Double (k*7) := by
  rintro ⟨ha,hb⟩
  let τ := wave flat (k*7)
  have hn : τ (-1) = scalar (-1) := by
    rw [map_neg,map_one]
    exact (wave_neg flat (k*7)).trans (ho.mul (by decide : Odd 7)).neg_one_pow
  have hr := second_row (c := fun y => (root 7-1) * (chi y + (-1)*chi (-y))) τ (finite_U L 1) (fun v => (first_rows hg v).trans (rhs_one _))
  rw [T_rhs (wave_triv flat k) _ _ hn (by simp)] at hr
  have ht := congrArg evalOne hr
  simp only [τ,map_add,map_mul,D.block_eval,ha,hb,zero_mul,add_zero,eval_scalar] at ht
  exact (mul_ne_zero r_ne (by norm_num : (14:ℂ) ≠ 0)) ht.symm

theorem phase_axis (h : balanced g k) :
    (D.axis:ℂ)^k * D.sumAt k false = conj (D.sumAt k true) := by
  have ht := phase_sum h
  rw [split_sum g] at ht
  have ha : (∑ i ∈ part g false, (phase k (g i):ℂ)) =
      D.sumAt k false * (D.origin false:ℂ)^k := by
    rw [← D.block_eval,block,map_sum]
    apply sum_congr rfl
    intro i hi
    simp [phase,mem_part.mp hi]
  have hinv (a : Circle) : conj (a:ℂ) = (a:ℂ)⁻¹ :=
    (Complex.inv_eq_conj (Circle.norm_coe _)).symm
  have hb : (∑ i ∈ part g true, (phase k (g i):ℂ)) =
      -conj (D.sumAt k true * (D.origin true:ℂ)^k) := by
    rw [← D.block_eval,block,map_sum,map_sum,← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    simp [phase,mem_part.mp hi,hinv]
  rw [ha,hb,← sub_eq_add_neg,sub_eq_zero,map_mul,map_pow,hinv,inv_pow,← div_eq_mul_inv] at ht
  have hh := (eq_div_iff (pow_ne_zero k (Circle.coe_ne_zero _))).mp ht
  rw [axis,Circle.coe_mul,mul_pow,← hh]
  ring

end Hepta.Diagram
