module
public import Hepta.ResValue

/-! Integer isolation of the cosine used by the polygon certificates. -/
@[expose] public section
noncomputable section
namespace Hepta.Q42
open Complex
open scoped ComplexConjugate

def poly7 (x : ℝ) := x^7-7*x^5+14*x^3-7*x-1

theorem rising {x y : ℝ} (hx : 49/25 ≤ x) (hxy : x ≤ y) : poly7 x ≤ poly7 y := by
  have h (z : ℝ) : poly7 z =
      (z-49/25)^7+343*(z-49/25)^6/25+46046*(z-49/25)^5/625+
      609168*(z-49/25)^4/3125+20438607*(z-49/25)^3/78125+
      1588742729*(z-49/25)^2/9765625+8466410407*(z-49/25)/244140625-4056922776/6103515625 := by
    unfold poly7
    ring
  rw [h,h]
  have he : 0 ≤ x-49/25 := sub_nonneg.mpr hx
  gcongr

theorem lower_base : 49/25 ≤ 2*(root 42).re := by
  rw [root,cis,exp_ofReal_mul_I_re]
  have ha : 49/25 ≤ 2*Real.cos (Real.pi/16) := by
    have h₂ : (7:ℝ)/5 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    have h₃ : (921:ℝ)/500 ≤ Real.sqrt (2 + Real.sqrt 2) :=
      Real.le_sqrt_of_sq_le (by linarith)
    rw [Real.cos_pi_div_sixteen,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact Real.le_sqrt_of_sq_le (by linarith)
  apply ha.trans
  gcongr
  apply le_of_lt (Real.cos_lt_cos_of_nonneg_of_le_pi _ _ _)
  all_goals try simp only [step, Nat.cast_ofNat]
  all_goals linarith [Real.pi_pos]

theorem base_poly : poly7 (2*(root 42).re) = 0 := by
  let z := root 42
  have hn : ‖z‖ = 1 := cis_norm _
  have hz : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
  have h₁ : (z^7).re = 1/2 := by
    unfold z
    rw [root_pow,cis,exp_ofReal_mul_I_re,show (7:ℕ)*step 42 = Real.pi/3 by
      unfold step
      norm_num
      ring,Real.cos_pi_div_three]
  have hs : ∀ x : ℂ, ‖x‖ = 1 → x+x⁻¹ = ((2*x.re:ℝ):ℂ) := by
    intro x hx
    rw [inv_eq_conj hx]
    apply Complex.ext <;> simp
    ring
  have h₂ : z^7 + (z^7)⁻¹ = 1 := by rw [hs _ (by simp [hn]),h₁]; norm_num
  change poly7 (2*z.re) = 0
  apply Complex.ofReal_injective
  unfold poly7
  push_cast
  have he : (2:ℂ)*z.re = z+z⁻¹ := by simpa using (hs z hn).symm
  rw [he]
  apply Eq.trans _ (sub_eq_zero.mpr h₂)
  field_simp
  ring

def big : ℤ := 10^40
def double : ℤ := 19776616524502570901394857658680172261305

theorem isolating : |(big:ℝ)*(2*(root 42).re) - double| ≤ 1 := by
  let x := 2*(root 42).re
  have hb : (0:ℝ) < big := by norm_num [big]
  have he : poly7 x = 0 := base_poly
  have h₀ : 49/25 ≤ (double:ℝ)/big := by norm_num [double,big]
  have hl : (double:ℝ)/big < x := by
    by_contra! h
    have h₁ : poly7 ((double:ℝ)/big) < 0 := by norm_num [big,double,poly7]
    exact (rising lower_base h).not_gt (by rw [he]; exact h₁)
  have hu : x < ((double:ℝ)+1)/big := by
    by_contra! h
    have h₁ : 0 < poly7 (((double:ℝ)+1)/big) := by norm_num [big,double,poly7]
    have h₂ := rising (h₀.trans (div_le_div_of_nonneg_right (by linarith) hb.le)) h
    linarith
  rw [div_lt_iff₀ hb] at hl
  rw [lt_div_iff₀ hb] at hu
  change |(big:ℝ)*x - double| ≤ 1
  rw [abs_le]
  constructor <;> linarith

end Hepta.Q42

