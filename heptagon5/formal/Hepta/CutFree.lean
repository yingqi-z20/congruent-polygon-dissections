module
public import Hepta.CutIdentity

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hub) {j k : ℕ}

open Petal
open scoped Classical
variable {p : ℂ} (w : Germ M.L p) (g : Iso)

theorem symbol_ne (hj : M.F.D.agrees j) {A B : ℝ} (ha : A≠0) :
    M.symbol j A B≠0 := by
  let x := (M.a:ℂ)^j
  let y := (M.b:ℂ)^j
  have hx : ‖x‖=1 := by simp [x,norm_pow]
  have hy : ‖y‖=1 := by simp [y,norm_pow]
  have hu : ‖x+y‖=1 := by
    have hf : x+y= -M.parity := eq_neg_of_add_eq_zero_left (M.sign_zero hj)
    rw [hf,norm_neg]
    simp [parity,apply_ite norm]
  have hn : x^2≠y^2 := by
    intro he
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
    · rw [← h,← two_mul,norm_mul,hx] at hu
      norm_num at hu
    simp [h] at hu
  intro he
  change (A:ℂ)*x+B*y=0 at he
  have ht := congrArg (starRingEnd ℂ) he
  rw [map_add,map_mul,map_mul,conj_ofReal,conj_ofReal,map_zero,
    ← inv_eq_conj hx,← inv_eq_conj hy] at ht
  have hx' := norm_ne_zero_iff.mp (show ‖x‖≠0 by rw [hx];exact one_ne_zero)
  have hy' := norm_ne_zero_iff.mp (show ‖y‖≠0 by rw [hy];exact one_ne_zero)
  field_simp at ht
  apply mul_ne_zero (ofReal_ne_zero.mpr ha) (sub_ne_zero.mpr hn)
  linear_combination x*he-y*ht

theorem uncut {A : ℝ} (ha : A≠0) (B : ℝ) :
    ∃ (p : ℂ) (w : Germ M.L p) (g : Iso), ¬M.Opened w g A B := by
  obtain ⟨j,hj,h⟩ := M.free_slice
  have hu := M.symbol_ne (B:=B) hj ha
  by_contra! hh
  apply h (M.symbol j A B/ -conj (M.symbol j A B))
  intro p w g
  rw [div_mul_eq_mul_div,eq_div_iff (neg_ne_zero.mpr ((map_ne_zero conj).mpr hu)),
    mul_comm _ (-conj _)]
  exact (M.derivative w g (hh _ w g) hj).symm

theorem a_arg : (M.a:ℂ).arg≠0 := by
  intro he
  have hx := norm_mul_exp_arg_mul_I (M.a:ℂ)
  simp [he] at hx
  have ha : M.a=1 := Circle.ext (by rw [Circle.coe_one]; exact hx.symm)
  apply M.first_two.1
  rw [ha,one_pow]

end Hepta.Mirror.Hub

