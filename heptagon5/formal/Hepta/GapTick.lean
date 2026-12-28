module
public import Hepta.CutInside

@[expose] public section
noncomputable section
namespace Hepta.Gap
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42

def tick (x : ℝ) : Circle := ⟨cis (x*(2*pi)),by change _ ∈ Metric.sphere (0:ℂ) 1;rw [Metric.mem_sphere,dist_zero_right,cis_norm]⟩

theorem tc (x : ℝ) : (tick x:ℂ)=cis (x*(2*pi)) := rfl

theorem tau (x : ℝ) : (tick x:ℂ)=exp (x*(2*(pi:ℂ)*I)) := by
  rw [tc,cis]
  push_cast
  ring_nf

theorem tick_add (x y : ℝ) : tick (x+y)=tick x*tick y := by
  apply Circle.ext
  rw [Circle.coe_mul,tc,tc,tc,add_mul,cis_add]

theorem tick_sub (x y : ℝ) : tick (x-y)=tick x/tick y := by
  apply Circle.ext
  rw [Circle.coe_div,tc,tc,tc,sub_mul,cis_sub]

theorem tick_mul (n : ℤ) (x : ℝ) : tick (n*x)=tick x^n := by
  apply Circle.ext
  rw [Circle.coe_zpow,tau,tau,ofReal_mul,ofReal_intCast,mul_assoc,exp_intCast_mul]

theorem tick_nat (n : ℕ) (x : ℝ) : tick (n*x)=tick x^n := by
  simpa using tick_mul (n:ℤ) x

theorem tick_iff {x : ℝ} : tick x=1 ↔ ∃ n : ℤ, x=n := by
  rw [← Circle.coe_inj,tau,Circle.coe_one,exp_eq_one_iff]
  have hn : 2*(pi:ℂ)*I ≠ 0 := by
    have : (pi:ℂ)≠0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
    exact mul_ne_zero (mul_ne_zero two_ne_zero this) I_ne_zero
  simp only [mul_left_inj' hn,← ofReal_intCast,ofReal_inj]

theorem tick_zero : tick 0=1 := tick_iff.mpr ⟨0,by simp⟩
theorem tick_one : tick 1=1 := tick_iff.mpr ⟨1,by simp⟩
theorem tick_neg (x : ℝ) : tick (-x)=(tick x)⁻¹ := by
  rw [← zero_sub x,tick_sub,tick_zero,one_div]

theorem tick_frac (x : ℝ) : tick (Int.fract x)=tick x := by
  rw [Int.fract,tick_sub,tick_iff.mpr ⟨⌊x⌋,rfl⟩,div_one]

theorem tick_in (a : Circle) : ∃ x : ℝ, 0≤x ∧ x<1 ∧ tick x=a := by
  let x := (a:ℂ).arg/(2*pi)
  refine ⟨Int.fract x,Int.fract_nonneg _,Int.fract_lt_one _,?_⟩
  rw [tick_frac]
  apply Circle.ext
  rw [tc,show x*(2*pi)=(a:ℂ).arg by exact div_mul_cancel₀ _ (by positivity)]
  simpa [cis] using norm_mul_exp_arg_mul_I (a:ℂ)

theorem tick_unit {x : ℝ} (hx : 0<x) (hu : x<1) : tick x≠1 := by
  rw [ne_eq,tick_iff]
  rintro ⟨n,rfl⟩
  norm_cast at hx hu
  omega

end Hepta.Gap

