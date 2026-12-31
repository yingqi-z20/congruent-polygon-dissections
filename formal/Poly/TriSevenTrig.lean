module

public import Poly.TriSevenOnePeak

@[expose] public section

/-! Angular estimates for the overlap construction. -/
noncomputable section
namespace Poly.TriSeven
open Hepta Real
open scoped Real

def cap (θ : ℝ) := 2*cos (π/3-θ)

variable {β L₀ ρ : ℝ}

theorem cap_eq (β : ℝ) : cap β = cos β + √3 * sin β := by
  rw [cap,cos_sub,cos_pi_div_three,sin_pi_div_three]
  ring

theorem cap_ge (hβ : 0 ≤ β) (hb : β ≤ π/3) : 1 ≤ cap β := by
  have h := cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr hb)
    (show π/3 ≤ π by linarith [pi_pos]) (sub_le_self _ hβ)
  rw [cos_pi_div_three] at h
  unfold cap
  linarith

private theorem sine_gap (hβ : 0 < β) (hb : β ≤ π/12) :
    3*sin β ≤ √3*(sin (3*β) - sin β) := by
  have hs := sin_pos_of_pos_of_lt_pi hβ (by linarith [pi_pos])
  have hc := cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ 2*β)
    (show π/6 ≤ π by linarith [pi_pos]) (by linarith)
  rw [cos_pi_div_six] at hc
  rw [sin_sub_sin,show (3*β-β)/2 = β by ring,show (3*β+β)/2 = 2*β by ring]
  have hh := mul_le_mul_of_nonneg_left hc (sqrt_nonneg 3)
  have he := sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have h₁ : 3 ≤ √3*(2*cos (2*β)) := by linarith
  simpa only [mul_assoc,mul_comm,mul_left_comm] using mul_le_mul_of_nonneg_left h₁ hs.le

private theorem cosine_gap (hβ : 0 < β) (hb : β ≤ π/12) :
    1-cos (3*β) < 3*sin β := by
  have hs := sin_pos_of_pos_of_lt_pi hβ (by linarith [pi_pos])
  have hc := cos_le_cos_of_nonneg_of_le_pi hβ.le
    (show π/3 ≤ π by linarith [pi_pos]) (by linarith)
  rw [cos_pi_div_three] at hc
  have hl : sin β < 1/2 := by
    have he := cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos] : 0 ≤ π/2-π/6)
      (show π/2-β ≤ π by linarith [pi_pos]) (by linarith [pi_pos])
    rw [cos_pi_div_two_sub,cos_pi_div_two_sub,sin_pi_div_six] at he
    exact he
  have hu : (1+2*cos β)^2 ≤ 9 := by nlinarith [cos_le_one β]
  have hv := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr (cos_le_one β))
  have hw : 3*(1-cos β) ≤ 2*sin β^2 := by
    nlinarith [cos_sq_add_sin_sq β,cos_le_one β]
  rw [cos_three_mul]
  nlinarith

theorem cap_strict (hβ : 0 < β) (hb : β ≤ π/12) : 1 + √3*sin β < cap (3*β) := by
  rw [cap_eq]
  linarith [sine_gap hβ hb,cosine_gap hβ hb]

theorem radius_estimate (hβ : 0 ≤ β) (hb : β ≤ π/12) (hl : 0 < L₀) (hl' : L₀ < 1)
    (hc : L₀*cap (3*β) ≤ 1) (hr : 0 < ρ) (he : ρ*cap β = L₀) :
    L₀ < ρ*cos β + (1-L₀) := by
  rcases hβ.eq_or_lt with rfl|hβ
  · rw [cap_eq,sin_zero,cos_zero] at he
    rw [cos_zero]
    linarith
  have h₁ : ρ ≤ L₀ := by
    have := mul_le_mul_of_nonneg_left (cap_ge hβ.le (by linarith [pi_pos])) hr.le
    linarith
  have h₂ := mul_lt_mul_of_pos_left (cap_strict hβ hb) hl
  have h₃ := mul_le_mul_of_nonneg_right h₁ (mul_nonneg (sqrt_nonneg 3)
    (sin_nonneg_of_nonneg_of_le_pi hβ.le (by linarith [pi_pos])))
  rw [cap_eq] at he
  linarith

end Poly.TriSeven
