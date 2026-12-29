module
public import Hepta.PetalThree

@[expose] public section
noncomputable section
namespace Hepta.Arc
open Complex
open scoped ComplexConjugate

open Q42 Petal
variable {ρ : ℂ}


theorem axisSq (h : Compass ρ) : vertical ρ ^ 2 = -3 := by
  have hs : IsPrimitiveRoot (ρ^7) 6 := h.prim.pow (by decide) (by decide)
  have hv := sixth hs
  have he : ρ^35 = 1-ρ^7 := by
    rw [show 35=21+14 by decide,pow_add,Axis.turn h,neg_one_mul]
    linear_combination -hv
  rw [vertical,he]
  linear_combination 4*hv

theorem flipAxis (ρ : ℂ) (h : Compass ρ) : conj (vertical ρ) = -vertical ρ := by
  apply Complex.ext <;> simp [Axis.re h]

theorem axisNorm (h : Compass ρ) : ‖vertical ρ‖^2 = 3 := by
  rw [← norm_pow,axisSq h,norm_neg,Complex.norm_ofNat]

def den (ρ : ℂ) (t : ℝ) := 1 - vertical ρ * (t:ℂ)
def unit (ρ : ℂ) (t : ℝ) := (1 + vertical ρ * (t:ℂ)) / den ρ t

variable (h : Compass ρ)
include h

theorem den_one (t : ℝ) : 1 ≤ ‖den ρ t‖ := by
  simpa [den,mul_re,Axis.re h] using abs_re_le_norm (den ρ t)

theorem den_ne (t : ℝ) : den ρ t ≠ 0 :=
  norm_ne_zero_iff.mp (by linarith only [den_one h t])

theorem unit_one (t : ℝ) : ‖unit ρ t‖ = 1 := by
  have hf : conj (den ρ t) = 1 + vertical ρ * t := by
    simp [den,flipAxis ρ h]
  rw [unit,← hf,norm_div,norm_conj,div_self (norm_ne_zero_iff.mpr (den_ne h t))]

theorem unit_ne (t : ℝ) : unit ρ t ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [unit_one h]; exact one_ne_zero)

theorem step_bound (a b : ℝ) :
    ‖unit ρ b - unit ρ a‖ ≤ 2 * ‖vertical ρ‖ * |b-a| := by
  have e : unit ρ b - unit ρ a =
      2 * vertical ρ * ((b-a:ℝ):ℂ) / (den ρ a * den ρ b) := by
    rw [unit,unit,ofReal_sub]
    field_simp [den_ne h a,den_ne h b]
    unfold den
    ring
  rw [e,norm_div,norm_mul,norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs]
  exact div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le (den_one h _) (den_one h _))

def mix (p : ℝ) (x y : ℂ) := (1-(p:ℂ))*x+(p:ℂ)*y

theorem unit_secant (a b p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ‖unit ρ ((1-p)*a+p*b) - mix p (unit ρ a) (unit ρ b)‖ ≤ 3/2 * (b-a)^2 := by
  let t := (1-p)*a+p*b
  have e : unit ρ t - mix p (unit ρ a) (unit ρ b) =
      ((6*p*(1-p)*(b-a)^2:ℝ):ℂ) / (den ρ t * den ρ a * den ρ b) := by
    unfold mix unit
    push_cast
    field_simp [den_ne h t,den_ne h a,den_ne h b]
    unfold den t
    push_cast
    ring_nf
    simp only [axisSq h]
    ring
  rw [e,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by have : 0 ≤ 1-p := sub_nonneg.mpr hp'; positivity),norm_mul,norm_mul]
  refine (div_le_self (by have : 0 ≤ 1-p := sub_nonneg.mpr hp'; positivity) (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (den_one h _) (den_one h _)) (den_one h _))).trans ?_
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (p-1/2)]) (sq_nonneg _)

end Hepta.Arc

