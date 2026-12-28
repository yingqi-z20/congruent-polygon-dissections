module
public import Hepta.DialLittle
public import Hepta.DialInput

@[expose] public section
noncomputable section
namespace Hepta.Dial
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42 Gap


theorem cs_nat (n : ℕ) (hn : n<1260) :
    |Real.cos (n*pi/630)*10000000000-Fine.cosine n|≤1 := by
  have he := Fine.estimate_small hn
  rw [Fine.ζ,root_pow,cis,exp_ofReal_mul_I_re,show n*step 1260=n*pi/630 by norm_num [step];ring] at he
  norm_num [H] at he
  exact he

theorem cs_int (n : ℤ) : |Real.cos (n*pi/630)*10000000000-cs n|≤1 := by
  let i := (n%1260).toNat
  have hi : i<1260 := by unfold i;omega
  have he : (n:ℝ)=i+1260*((n/1260:ℤ):ℝ) := by
    exact_mod_cast (show n=(i:ℤ)+1260*(n/1260) by unfold i;omega)
  rw [show (n:ℝ)*pi/630=i*pi/630+((n/1260:ℤ):ℝ)*(2*pi) by
    linear_combination pi/630*he,Real.cos_add_int_mul_two_pi]
  exact cs_nat i hi

theorem sn_int (n : ℤ) : |Real.sin (n*pi/630)*10000000000-cs (n-315)|≤1 := by
  have he := cs_int (n-315)
  push_cast at he
  rw [show ((n:ℝ)-315)*pi/630=n*pi/630-pi/2 by ring,Real.cos_sub_pi_div_two] at he
  exact he

theorem distance (k : ℤ) : |(rem k:ℝ)/scale|≤1/1260 := by
  have h₀ : -(stride/2)≤rem k ∧ rem k≤stride/2 := by
    norm_num [rem,nearest,stride]
    omega
  have hf : -(771751936:ℝ)≤rem k ∧ (rem k:ℝ)≤771751936 := by
    exact_mod_cast h₀
  rw [abs_le]
  norm_num [scale,stride]
  constructor <;> linarith

theorem split (k : ℤ) :
    |Real.cos (k*pi/scale)*10000000000 -
      ((cs (nearest k):ℝ)*(1-(part k/(den:ℝ))^2/2)-cs (nearest k-315)*(part k/(den:ℝ)))|≤404 := by
  have ht : |(rem k:ℝ)/scale*pi|≤1/400 := by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    linarith only [mul_le_mul (distance k) Real.pi_lt_d6.le Real.pi_pos.le (by norm_num)]
  have hu : |(rem k:ℝ)/scale*pi-part k/(den:ℝ)|≤1/10^9 := by
    rw [show (rem k:ℝ)/scale*pi-part k/(den:ℝ)=rem k/(scale:ℝ)*(pi-3141593/1000000) by
      norm_num [part,den];ring,abs_mul]
    have he : |pi-3141593/1000000|≤1/1000000 := by
      rw [abs_le];constructor <;> linarith [Real.pi_lt_d6,Real.pi_gt_d6]
    linarith only [mul_le_mul (distance k) he (abs_nonneg _) (by norm_num)]
  rw [show (k:ℝ)*pi/scale=nearest k*pi/630+rem k/(scale:ℝ)*pi by
    norm_num [rem,scale,stride];ring]
  exact translate _ ht hu (cs_int _) (sn_int _)

end Hepta.Dial

