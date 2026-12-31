module

public import Rounding.CutoffWeight

@[expose] public section

/-! Comparison with the interpolation at an edge's own layer. The part of
the error proportional to that layer's weight fits into the interior
margin of the interpolated value. Only the terminal tail remains. -/

noncomputable section
namespace Rounding.Cutoff
variable {n H t : ℕ} {M ε f g : ℝ}

theorem interpolation (hH : 1 ≤ H) (hscale : M ≤ ε * H)
    (j : Fin n → ℕ) (k : ℕ) (a : Fin n → ℝ)
    (hjk : ∀ i, a i ≠ 0 → j i ≤ k ∧ k ≤ j i+1)
    (hfg : ∑ i, a i = f-g) (hM : ∑ i, |a i| ≤ M) :
    |f - (∑ i, weight H t (j i) * a i) -
      ((1-weight H t k)*f + weight H t k*g)| ≤ weight H t k * ε + M/(2:ℝ)^t := by
  let u := weight H t k
  let w (i : Fin n) := weight H t (j i)
  have hu : 0 ≤ u := weight_nonneg ..
  have h : 0 < (H:ℝ) := by exact_mod_cast hH
  have he : f - (∑ i, w i * a i) - ((1-u)*f + u*g) = ∑ i, (u-w i) * a i := by
    simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,hfg]
    ring
  have hc : 0 ≤ u/H + 1/(2:ℝ)^t := by positivity
  rw [he]
  calc
    _ ≤ ∑ i, |(u-w i) * a i| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ i, (u/H + 1/(2:ℝ)^t) * |a i| := by
      apply Finset.sum_le_sum
      intro i _
      by_cases ha : a i = 0
      · simp [ha]
      rw [abs_mul,abs_sub_comm]
      exact mul_le_mul_of_nonneg_right (adjacent hH t (hjk i ha).1 (hjk i ha).2)
        (abs_nonneg _)
    _ = (u/H + 1/(2:ℝ)^t) * ∑ i, |a i| := (Finset.mul_sum ..).symm
    _ ≤ (u/H + 1/(2:ℝ)^t) * M := mul_le_mul_of_nonneg_left hM hc
    _ ≤ u * ε + M/(2:ℝ)^t := by
      rw [add_mul,div_mul_eq_mul_div,div_mul_eq_mul_div,one_mul]
      apply add_le_add_left
      rw [div_le_iff₀ h,mul_assoc]
      exact mul_le_mul_of_nonneg_left hscale hu

theorem overflow {l r y δ : ℝ} (hlr : l ≤ r) (hδ : 0 ≤ δ)
    (hl : l-y ≤ δ) (hr : y-r ≤ δ) : max (l-y) 0 + max (y-r) 0 ≤ δ := by
  rcases le_total y l with h|h
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr (h.trans hlr)),add_zero]
    exact hl
  rw [max_eq_right (sub_nonpos.mpr h),zero_add]
  exact max_le hr hδ

theorem slack {u y δ : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (hδ : 0 ≤ δ)
    (hg : ε ≤ g ∧ g ≤ 1-ε) (he : |y - ((1-u)*f + u*g)| ≤ u*ε + δ) :
    max (min 0 f-y) 0 + max (y-max 1 f) 0 ≤ δ := by
  obtain ⟨he₁,he₂⟩ := abs_le.mp he
  have hmin := min_le_left (0:ℝ) f
  have hmax := le_max_left (1:ℝ) f
  refine overflow (by linarith) hδ ?_ ?_
  · have h₁ := mul_le_mul_of_nonneg_left (min_le_right (0:ℝ) f) (sub_nonneg.mpr hu')
    have h₂ := mul_le_mul_of_nonneg_left (show min 0 f + ε ≤ g by linarith [hg.1]) hu
    linarith
  · have h₁ := mul_le_mul_of_nonneg_left (le_max_right (1:ℝ) f) (sub_nonneg.mpr hu')
    have h₂ := mul_le_mul_of_nonneg_left (show g ≤ max 1 f - ε by linarith [hg.2]) hu
    linarith

end Rounding.Cutoff
