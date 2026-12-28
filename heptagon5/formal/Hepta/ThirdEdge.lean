module
public import Hepta.FirstMoment

@[expose] public section
noncomputable section
namespace Hepta.WeightMoment
open Set Complex Function Finset Gr Rot
open scoped ComplexConjugate

/-- Coefficients through degree two after shifting a view. -/
def Second (g : Fin 5 → Placement) (j : ℕ) :=
  ∃ v w y : Bool → ℂ, (∀ b, (∑ i, value (g i) j v b) = 1) ∧
    (∀ b, ∑ i, (value (g i) (j+1) w b + swapConj b (g i).t * value (g i) j v b) = 0) ∧
    ∀ b, ∑ i, (value (g i) (j+2) y b + swapConj b (g i).t * value (g i) (j+1) w b +
      (2:ℂ)⁻¹ * (swapConj b (g i).t)^2 * value (g i) j v b) = 0

variable {L : Layout 7} {g : Fin 5 → Placement}

theorem M_three_move {P : Mass} (hP : M 0 P = 0) (t : ℂ) :
    M 3 (X t * P) = M 3 P + 3 * t * M 2 P + 3 * t^2 * M 1 P := by
  have h : M 3 (X t * P) = M 3 P + 3*t*M 2 P + 3*t^2*M 1 P + t^3*M 0 P := by
    have hz (k : ℕ) : M k P = ∑ z ∈ P.coeff.hasFiniteSupport.toFinset,
        (P.coeff z : ℂ) * (z+0)^k := by simpa using M_move P k 0
    rw [M_move,hz,hz,hz,hz]
    simp only [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [h,hP,mul_zero,add_zero]

theorem eval_third (hg : L.realizes g) (j : ℕ) (b : Bool) :
    (∑ i, (value (g i) (j+2) (coeff L 3 (j+2)) b +
      (3 * swapConj b (g i).t) * value (g i) (j+1) (coeff L 2 (j+1)) b +
      (3 * (swapConj b (g i).t)^2) * value (g i) j (coeff L 1 j) b)) =
    ∑ᶠ y : Circle, wave (j+2) y * rhs 3 y := by
  simp_rw [← shifted,mul_finsum]
  have hf (i : Fin 5) :=
    (finite (L:=L) (g i) b 3).fun_mul_right (wave (j+2))
  have ht (i : Fin 5) := ((finite (L:=L) (g i) b 2).fun_mul_right (wave (j+1))).fun_mul_right
    (fun _ => 3 * swapConj b (g i).t)
  have hv (i : Fin 5) := ((finite (L:=L) (g i) b 1).fun_mul_right (wave j)).fun_mul_right
    (fun _ => 3 * (swapConj b (g i).t)^2)
  simp_rw [← finsum_add_distrib (hf _) (ht _),
    ← finsum_add_distrib ((hf _).fun_add (ht _)) (hv _)]
  rw [← finsum_sum_comm univ _ (fun i _ => ((hf i).fun_add (ht i)).fun_add (hv i))]
  refine congrArg finsum (funext fun y => ?_)
  rw [← show _ = rhs 3 y from boundary_rows hg (b,y) 3,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [M_three_move (P:=L.boundary 0 ((g i).perm (b,y))) (M_tips_zero (L.shape.viewed _) (rayDir_ne (by decide) _))]
  have h : (g i).vec (b,y) = (y:ℂ) * swapConj b (g i).t := rfl
  simp only [h,wave,pow_succ,U]
  have hy := Circle.coe_ne_zero y
  field_simp

theorem rhs_zero {j : ℕ} (h : ¬7 ∣ j) (k : ℕ) :
    (∑ᶠ y : Circle, wave j y * rhs k y) = 0 := by
  let s := ∑ᶠ y : Circle, wave j y * rhs k y
  have he : s = ((root 7)^j)⁻¹ * s := by
    unfold s
    rw [mul_finsum,← finsum_comp_equiv (Equiv.mulLeft r)]
    refine congrArg finsum (funext fun y => ?_)
    simp only [Equiv.coe_mulLeft,rhs_period,wave,Circle.coe_mul,mul_inv_rev,mul_pow,
      show (r:ℂ) = root 7 from rfl,inv_pow]
    ring
  have hp : (root 7)^j ≠ 1 := mt ((root_primitive (by decide : 0 < 7)).pow_eq_one_iff_dvd j).mp h
  exact (mul_eq_zero.mp (by rw [sub_mul,one_mul,← he,sub_self] :
    (1-((root 7)^j)⁻¹)*s = 0)).resolve_left
    (sub_ne_zero.mpr fun e => hp (inv_eq_one.mp e.symm))

theorem edge_second (hg : L.realizes g) {j : ℕ} (h : 7 ∣ j) (ho : Odd j) : Second g j := by
  let c := (root 7-1)*14
  have hc : c ≠ 0 := mul_ne_zero r_ne (by norm_num)
  refine ⟨fun b => coeff L 1 j b / c,fun b => coeff L 2 (j+1) b / (2*c),
    fun b => coeff L 3 (j+2) b / (6*c),?_,?_,?_⟩
  · intro b
    have he : (∑ i, value (g i) j (coeff L 1 j) b) = c := (eval_first hg j b).trans (rhs_first h ho)
    apply Eq.trans _ ((congrArg (· / c) he).trans (div_self hc))
    rw [Finset.sum_div]
    exact sum_congr rfl fun i _ => (mul_div_assoc _ _ _).symm
  · intro b
    apply Eq.trans _ (show (∑ᶠ y : Circle, wave (j+1) y * rhs 2 y)/(2*c) = 0 by
      rw [rhs_second h,zero_div])
    rw [← eval_second hg j b,Finset.sum_div]
    refine sum_congr rfl fun i _ => ?_
    simp only [value]
    field_simp
  · intro b
    apply Eq.trans _ (show (∑ᶠ y : Circle, wave (j+2) y * rhs 3 y)/(6*c) = 0 by
      rw [rhs_zero (show ¬7 ∣ j+2 by omega),zero_div])
    rw [← eval_third hg j b,Finset.sum_div]
    refine sum_congr rfl fun i _ => ?_
    simp only [value]
    field_simp
    ring

end Hepta.WeightMoment

