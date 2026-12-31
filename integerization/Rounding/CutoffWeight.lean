module

public import Rounding.Transit

@[expose] public section

/-! Geometric taper for §2 of `families/整数化.md`. Each layer decreases
the weight by 1/H times the new weight. Every H layers it at least halves. -/

noncomputable section
namespace Rounding.Cutoff

def ratio (H : ℕ) : ℝ := H / ((H:ℝ)+1)

def weight (H t j : ℕ) : ℝ := if j ≤ H*t then ratio H ^ j else 0

theorem ratio_nonneg (H : ℕ) : 0 ≤ ratio H := by unfold ratio; positivity

theorem ratio_le (H : ℕ) : ratio H ≤ 1 := by
  rw [ratio,div_le_one (by positivity)]
  linarith

theorem weight_nonneg (H t j : ℕ) : 0 ≤ weight H t j := by
  rw [weight]
  split
  · exact pow_nonneg (ratio_nonneg _) _
  · exact le_rfl

theorem weight_le (H t j : ℕ) : weight H t j ≤ 1 := by
  rw [weight]
  split
  · exact pow_le_one₀ (ratio_nonneg _) (ratio_le _)
  · exact zero_le_one

@[simp] theorem weight_zero (H t : ℕ) : weight H t 0 = 1 := by simp [weight]

theorem weight_support {H t j : ℕ} (h : weight H t j ≠ 0) : j ≤ H*t := by
  by_contra he
  exact h (ite_eq_right he)

theorem ratio_diff (H j : ℕ) :
    (ratio H ^ j - ratio H ^ (j+1)) * (H:ℝ) = ratio H ^ (j+1) := by
  have hr : ratio H * ((H:ℝ)+1) = H := div_mul_cancel₀ _ (by positivity)
  have he : (H:ℝ) - ratio H * (H:ℝ) = ratio H := by linarith
  rw [pow_succ]
  calc
    _ = ratio H ^ j * ((H:ℝ) - ratio H * H) := by ring
    _ = _ := by rw [he]

/-- Bernoulli estimate in a form that avoids inverting the ratio. -/
theorem ratio_bern (H j : ℕ) : ratio H ^ j * ((H:ℝ)+j) ≤ H := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : ratio H ^ (j+1) ≤ ratio H ^ j := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg (ratio_nonneg _) _) (ratio_le _)
    rw [Nat.cast_succ]
    linarith [ratio_diff H j,mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) j)]

theorem ratio_tail {H : ℕ} (hH : 1 ≤ H) (t : ℕ) :
    ratio H ^ (H*t) ≤ 1/(2:ℝ)^t := by
  have h : 0 < (H:ℝ) := by exact_mod_cast hH
  have he : ratio H ^ H ≤ 1/2 := by
    apply (mul_le_mul_iff_left₀ h).mp
    linarith [ratio_bern H H]
  simpa only [pow_mul,div_pow,one_pow] using
    pow_le_pow_left₀ (pow_nonneg (ratio_nonneg H) H) he t

theorem adjacent {H : ℕ} (hH : 1 ≤ H) (t : ℕ) {j k : ℕ}
    (hj : j ≤ k) (hk : k ≤ j+1) :
    |weight H t j - weight H t k| ≤ weight H t k / H + 1/(2:ℝ)^t := by
  have h : 0 < (H:ℝ) := by exact_mod_cast hH
  have hp := weight_nonneg H t k
  rcases hj.eq_or_lt with rfl|hj
  · rw [sub_self,abs_zero]
    positivity
  have e : k = j+1 := by omega
  by_cases he : k ≤ H*t
  · have hh : weight H t j - weight H t k = weight H t k / H := by
      rw [weight,weight,ite_eq_left (hj.le.trans he),ite_eq_left he,e,eq_div_iff h.ne',
        ratio_diff]
    rw [hh,abs_of_nonneg (by positivity)]
    exact le_add_of_nonneg_right (by positivity)
  rw [show weight H t k = 0 from ite_eq_right he,zero_div,zero_add,sub_zero,
    abs_of_nonneg (weight_nonneg _ _ _)]
  by_cases h' : j ≤ H*t
  · have hj' : j = H*t := by omega
    rw [weight,ite_eq_left h',hj']
    exact ratio_tail hH t
  rw [weight,ite_eq_right h']
  positivity

end Rounding.Cutoff
