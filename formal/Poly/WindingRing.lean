module

public import Poly.WindingRingBasic
public import Poly.Sector

@[expose] public section

/-! Soundness of the exact arithmetic used by the ten- and twelve-sided
certificates. For n = 10 we have f² = f+1 and for n = 12 we have f² = 3.
In either case conjugation replaces r by f-r. -/
noncomputable section
namespace Poly.Winding
open Hepta Complex
open scoped ComplexConjugate
variable {n : ℕ}

theorem f_ten : f 10 = (1 + Real.sqrt 5) / 2 := by
  rw [f,root,cis,exp_ofReal_mul_I_re,Hepta.step]
  norm_num
  rw [show 2 * Real.pi / 10 = Real.pi / 5 by ring,Real.cos_pi_div_five]
  ring

theorem f_twelve : f 12 = Real.sqrt 3 := by
  rw [f,root,cis,exp_ofReal_mul_I_re,Hepta.step]
  norm_num
  rw [show 2 * Real.pi / 12 = Real.pi / 6 by ring,Real.cos_pi_div_six]
  ring

theorem f_sq_ten : f 10 ^ 2 = f 10 + 1 := by
  rw [f_ten]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

theorem f_sq_twelve : f 12 ^ 2 = 3 := by
  rw [f_twelve,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

namespace Quadratic

def eval (n : ℕ) (u : Q) : ℝ := (u.1:ℝ) + u.2 * f n

theorem eval_sub (n : ℕ) (u v : Q) : eval n (u-v) = eval n u - eval n v := by
  simp [eval]
  ring

theorem eval_prod (hn : n = 10 ∨ n = 12) (u v : Q) :
    eval n (prod n u v) = eval n u * eval n v := by
  rcases hn with rfl|rfl <;> simp [eval,prod]
  · linear_combination -((u.2:ℝ)*v.2) * f_sq_ten
  · linear_combination -((u.2:ℝ)*v.2) * f_sq_twelve

theorem eval_step_first (n : ℕ) (p : V) :
    eval n (first (step n p)) = -eval n (second p) := by
  by_cases h : n = 10 <;> simp [eval,first,second,step,h,add_comm]

theorem eval_step_second (hn : n = 10 ∨ n = 12) (p : V) :
    eval n (second (step n p)) = eval n (first p) + f n * eval n (second p) := by
  rcases hn with rfl|rfl <;> simp [eval,first,second,step]
  · linear_combination -(p.2.2.2:ℝ) * f_sq_ten
  · linear_combination -(p.2.2.2:ℝ) * f_sq_twelve

private theorem signTest_pos {D x y : ℤ} (hd : 0 < D) (h : signTest D x y = true) :
    (0:ℝ) < x + y * Real.sqrt D := by
  have hd' : (0:ℝ) < D := by exact_mod_cast hd
  have hs : ((y:ℝ) * Real.sqrt D) ^ 2 = (D:ℝ) * y * y := by
    rw [mul_pow,Real.sq_sqrt hd'.le]
    ring
  have hy (hy : 0 < y) : (0:ℝ) < y * Real.sqrt D :=
    mul_pos (by exact_mod_cast hy) (Real.sqrt_pos.mpr hd')
  unfold signTest at h
  split at h
  · rename_i hx
    have hx' : (0:ℝ) ≤ x := by exact_mod_cast hx
    simp only [Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with h|h
    · exact add_pos_of_nonneg_of_pos hx' (hy h)
    · have h' : ((y:ℝ) * Real.sqrt D) ^ 2 < (x:ℝ)^2 := by
        rw [hs,sq]
        exact_mod_cast h
      linarith [(abs_lt_of_sq_lt_sq' h' hx').1]
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    have h' : (x:ℝ)^2 < ((y:ℝ) * Real.sqrt D) ^ 2 := by
      rw [hs,sq]
      exact_mod_cast h.2
    linarith [(abs_lt_of_sq_lt_sq' h' (hy h.1).le).1]

theorem isPos_spec (hn : n = 10 ∨ n = 12) {w : Q} (h : isPos n w = true) :
    0 < eval n w := by
  rcases hn with rfl|rfl
  · change signTest 5 (2*w.1 + w.2) w.2 = true at h
    have h' := signTest_pos (by decide : (0:ℤ) < 5) h
    push_cast at h'
    rw [eval,f_ten]
    linarith
  · change signTest 3 w.1 w.2 = true at h
    have h' := signTest_pos (by decide : (0:ℤ) < 3) h
    push_cast at h'
    rw [eval,f_twelve]
    exact h'

end Quadratic

open Quadratic

theorem val_pair (n : ℕ) (p : V) :
    val n p = (eval n (first p) : ℂ) + (eval n (second p) : ℂ) * root n := by
  simp [val,eval,first,second]

@[simp] theorem val_zero (n : ℕ) : val n 0 = 0 := by simp [val]

theorem val_add (n : ℕ) (p q : V) : val n (p+q) = val n p + val n q := by
  simp [val]
  ring

theorem val_sub (n : ℕ) (p q : V) : val n (p-q) = val n p - val n q := by
  simp [val]
  ring

theorem val_neg (n : ℕ) (p : V) : val n (-p) = -val n p := by
  rw [← zero_sub, val_sub, val_zero,zero_sub]

theorem val_step (hn : n = 10 ∨ n = 12) (p : V) :
    val n (Quadratic.step n p) = root n * val n p := by
  have h : root n * conj (root n) = 1 := by
    rw [mul_conj, normSq_eq_norm_sq,show ‖root n‖ = 1 from cis_norm _,one_pow,ofReal_one]
  rw [val_pair,val_pair,eval_step_first,eval_step_second hn,ofReal_neg,
    ofReal_add,ofReal_mul,show (f n:ℂ) = root n + conj (root n) from (add_conj _).symm]
  linear_combination (eval n (second p) : ℂ) * h

theorem val_turn (hn : n = 10 ∨ n = 12) (j : ℕ) (p : V) :
    val n (turn n j p) = root n ^ j * val n p := by
  induction j with
  | zero => rw [turn,pow_zero,one_mul]
  | succ j ih => rw [turn,val_step hn,ih,pow_succ',mul_assoc]

theorem val_flip (hn : n = 10 ∨ n = 12) (p : V) :
    val n (flip n p) = conj (val n p) := by
  rw [val_pair,val_pair]
  change (eval n (second (Quadratic.step n p)) : ℂ) +
    (eval n (first (Quadratic.step n p)) : ℂ) * root n = _
  rw [eval_step_second hn,eval_step_first,ofReal_neg,ofReal_add,ofReal_mul,
    show (f n:ℂ) = root n + conj (root n) from (add_conj _).symm,
    map_add,map_mul,conj_ofReal,conj_ofReal]
  ring

theorem det_val (hn : n = 10 ∨ n = 12) (p q : V) :
    det (val n p) (val n q) = eval n (cross n p q) * (root n).im := by
  rw [val_pair,val_pair,cross,eval_sub,eval_prod hn,eval_prod hn]
  simp only [det, add_re, mul_re, add_im, mul_im, ofReal_re, ofReal_im]
  ring

theorem positive_spec (hn : n = 10 ∨ n = 12) {p q r : V} (hp : positive n p q r = true) :
    0 < det (val n q - val n p) (val n r - val n p) := by
  rw [← val_sub, ← val_sub, det_val hn]
  exact mul_pos (isPos_spec hn hp) (sec_root_im_pos (by omega))

theorem parallel_spec (hn : n = 10 ∨ n = 12) {p q r s : V}
    (hp : parallel n p q r s = true) :
    det (val n q - val n p) (val n s - val n r) = 0 := by
  rw [← val_sub, ← val_sub, det_val hn]
  simp only [parallel,Bool.and_eq_true,decide_eq_true_eq] at hp
  simp [eval,hp.1,hp.2]

end Poly.Winding
