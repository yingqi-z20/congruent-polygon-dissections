module
public import Hepta.DialSplit

@[expose] public section
noncomputable section
namespace Hepta.Dial
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42 Gap


theorem ratio (k : ℤ) :
    (num k:ℝ)/denom =
      ((cs (nearest k):ℝ)*(1-(part k/(den:ℝ))^2/2)-cs (nearest k-315)*(part k/(den:ℝ)))/1000 := by
  norm_num [num,denom,den,scale,stride]
  ring

theorem rounding (k : ℤ) : (cos k:ℝ) ≤ (num k:ℝ)/denom ∧ (num k:ℝ)/denom < cos k+1 := by
  have hd : 0<denom := by decide +kernel
  have hr : 0<(denom:ℝ) := by exact_mod_cast hd
  rw [le_div_iff₀ hr,div_lt_iff₀ hr]
  exact_mod_cast And.intro (Int.ediv_mul_le (num k) hd.ne') (Int.lt_ediv_add_one_mul_self (num k) hd)

/-- Arbitrarily signed input on a fixed mesh, measured in half-turns.
The approximation uses seven decimal places, with error at most two units. -/
theorem cos_ok (k : ℤ) : |Real.cos (k*pi/scale)*10000000-cos k|≤2 := by
  have h := split k
  have r := rounding k
  rw [ratio] at r
  rw [abs_le] at h ⊢
  constructor <;> linarith

theorem sin_ok (k : ℤ) : |Real.sin (k*pi/scale)*10000000-sin k|≤2 := by
  have h := cos_ok (scale/2-k)
  rw [show ((↑(scale/2-k)):ℝ)*pi/scale=pi/2-k*pi/scale by
    norm_num [scale,stride];ring,Real.cos_pi_div_two_sub] at h
  exact h

theorem band {x : ℝ} {m n : ℤ} (h : |x*10000000-m|≤2) (e : m=n) :
    ((n:ℝ)-2)/10000000≤x ∧ x≤((n:ℝ)+2)/10000000 := by
  rw [e,abs_le] at h
  constructor <;> linarith

theorem cos_at {x : ℝ} (k n : ℤ) (h : (k:ℝ)/scale=x) (e : cos k=n) :
    ((n:ℝ)-2)/10000000≤Real.cos (x*pi) ∧ Real.cos (x*pi)≤((n:ℝ)+2)/10000000 := by
  rw [← h,div_mul_eq_mul_div]
  exact band (cos_ok k) e

theorem sin_at {x : ℝ} (k n : ℤ) (h : (k:ℝ)/scale=x) (e : sin k=n) :
    ((n:ℝ)-2)/10000000≤Real.sin (x*pi) ∧ Real.sin (x*pi)≤((n:ℝ)+2)/10000000 := by
  rw [← h,div_mul_eq_mul_div]
  exact band (sin_ok k) e

end Hepta.Dial

