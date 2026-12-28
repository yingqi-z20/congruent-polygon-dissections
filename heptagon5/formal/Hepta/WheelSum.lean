module
public import Hepta.WheelSize

@[expose] public section
noncomputable section
namespace Hepta.Q42
open Complex
open scoped ComplexConjugate

open Set
variable {ρ x y : ℂ}

open Finset

theorem cycle_sum {n : ℕ} [NeZero n] {j : ℕ} (hj : 0<j) (hn : j<n) (z : ℂ) :
    ∑ i : Cycle n, ((i.val:ℂ)*z)^j = 0 := by
  let a := Cycle.basic (NeZero.pos n) 1
  have ha : (a.val:ℂ)^j ≠ 1 := by
    change (root n ^ 1)^j≠1
    rw [pow_one]
    exact (root_primitive (NeZero.pos n)).pow_ne_one_of_pos_of_lt hj.ne' hn
  let f := fun i : Cycle n => ((i.val:ℂ)*z)^j
  have ht : (a.val:ℂ)^j * (∑ i, f i) = (∑ i, f i) := by
    conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft a)]
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by simp [f,mul_pow,mul_assoc]
  by_contra he
  exact ha (mul_right_cancel₀ he (ht.trans (one_mul _).symm))

theorem cycle_re {n : ℕ} [NeZero n] {j : ℕ} (hj : 0<j) (hn : j<n) (z : ℂ) :
    ∑ i : Cycle n, (((i.val:ℂ)*z)^j).re = 0 := by
  rw [← Complex.re_sum,cycle_sum hj hn,zero_re]

theorem weighted_re {z : ℂ} (hu : ‖z‖=1) (he : z.re ≤ 13/20) :
    20*(z^3).re + 54*(z^2).re + 36*(z^1).re + 2 ≤ 0 := by
  have ht := sq_norm_sub_sq_re z
  rw [hu] at ht
  have h := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (sq_nonneg (z.re+1))
  rw [pow_succ z 2,pow_two,pow_one]
  simp only [mul_re,mul_im]
  linarith only [h,ht,congrArg (fun x => z.re*x) ht]

theorem cycle_open {n : ℕ} [NeZero n] (hn : 4≤n) (hx : ‖x‖=1) :
    ∃ i : Cycle n, 13/20 < ((i.val:ℂ)*x).re := by
  by_contra! h
  have ht := sum_nonpos (s:=(univ : Finset (Cycle n))) fun i _ =>
    weighted_re (by rw [norm_mul,Circle.norm_coe,hx,mul_one]) (h i)
  simp only [sum_add_distrib,← mul_sum,cycle_re (by decide : 0<3) (by omega : 3<n),
    cycle_re (by decide : 0<2) (by omega : 2<n),cycle_re (by decide : 0<1) (by omega : 1<n),
    mul_zero,zero_add,sum_const,card_univ,Cycle.card,nsmul_eq_mul] at ht
  exact (not_lt.mpr ht) (by positivity)

end Hepta.Q42

