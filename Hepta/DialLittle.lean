module
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Hepta.FineCos
public import Hepta.GapChord

@[expose] public section
noncomputable section
namespace Hepta.Dial
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42 Gap


variable {θ u : ℝ}

theorem small_sine (ht : |θ|≤1/400) (hu : |θ-u|≤1/10^9) :
    |Real.sin θ-u|≤2/10^8 := by
  have hs := Real.abs_sin_sub_le_abs_sin_pow_three (ht.trans (by norm_num))
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs.trans ht) 3
  exact (abs_sub_le _ θ _).trans (by linarith)

theorem small_half (ht : |θ|≤1/400) (hu : |θ-u|≤1/10^9) :
    |2*Real.sin (θ/2)-u|≤1/10^8 := by
  have ha : |θ/2|≤1/800 := by rw [abs_div,abs_of_pos (show (0:ℝ)<2 from two_pos)];linarith
  have hs := Real.abs_sin_sub_le_abs_sin_pow_three (ha.trans (by norm_num))
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs.trans ha) 3
  have h₂ := abs_le.mp (hs.trans h₁)
  rw [abs_le] at hu ⊢
  constructor <;> linarith

theorem small_cosine (ht : |θ|≤1/400) (hu : |θ-u|≤1/10^9) :
    |Real.cos θ-(1-u^2/2)|≤1/10^9 := by
  have he : Real.cos θ-(1-u^2/2)=
      -(2*Real.sin (θ/2)-u)*(2*Real.sin (θ/2)+u)/2 := by
    have hh := Real.cos_two_mul_eq_one_sub (θ/2)
    rw [mul_div_cancel₀ _ two_ne_zero] at hh
    linarith
  have ha : |2*Real.sin (θ/2)+u|≤1/100 := by
    have h₁ := abs_le.mp (show |Real.sin (θ/2)|≤1/800 from Real.abs_sin_le_abs.trans
      (by rw [abs_div,abs_of_pos (show (0:ℝ)<2 from two_pos)];linarith))
    rw [abs_le] at ht hu ⊢
    constructor <;> linarith
  rw [he,abs_div,abs_mul,abs_neg,abs_of_pos (show (0:ℝ)<2 from two_pos)]
  linarith only [mul_le_mul (small_half ht hu) ha (abs_nonneg _) (by positivity)]

theorem product {x y s t : ℝ} (hx : |x|≤1) (ht : |t|≤2)
    (he : |x*10000000000-s|≤1) (hf : |y-t|≤2/10^8) :
    |x*y*10000000000-s*t|≤202 := by
  rw [show x*y*10000000000-s*t=x*(y-t)*10000000000+(x*10000000000-s)*t by ring]
  apply (abs_add_le _ _).trans
  simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<10000000000)]
  linarith only [mul_le_mul hx hf (abs_nonneg _) (by norm_num),mul_le_mul he ht (abs_nonneg _) (by norm_num)]

theorem translate (v : ℝ) (ht : |θ|≤1/400) (hu : |θ-u|≤1/10^9) {c s : ℝ}
    (hc : |Real.cos v*10000000000-c|≤1) (hs : |Real.sin v*10000000000-s|≤1) :
    |Real.cos (v+θ)*10000000000-(c*(1-u^2/2)-s*u)|≤404 := by
  have hb : |u|≤1 := by rw [abs_le] at ht hu ⊢;constructor <;> linarith
  have hw : |1-u^2/2|≤2 := by
    have hp := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at hp
    rw [abs_le]
    constructor <;> linarith [sq_nonneg u]
  have ha := product (Real.abs_cos_le_one _) hw hc ((small_cosine ht hu).trans (by norm_num))
  have hd := product (Real.abs_sin_le_one _) (hb.trans (by norm_num : (1:ℝ)≤2)) hs (small_sine ht hu)
  rw [Real.cos_add,abs_le]
  rw [abs_le] at ha hd
  constructor <;> linarith

end Hepta.Dial

