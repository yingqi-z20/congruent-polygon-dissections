module
public import Hepta.FineRoot

@[expose] public section
noncomputable section
namespace Hepta.Fine
open Complex
open scoped ComplexConjugate

open Q42

def B : ℤ := 10^32
def base : ℤ := 199997513332338361758110938083815

theorem Bpos : 0 < (B:ℝ) := by norm_num [B]

theorem rising30 {x y : ℝ} (h₁ : 49/25 ≤ x) (h₂ : 49/25 ≤ pol2 x)
    (h₃ : 49/25 ≤ pol3 (pol2 x)) (h : x≤y) :
    pol5 (pol3 (pol2 x)) ≤ pol5 (pol3 (pol2 y)) :=
  five_up h₃ (three_up h₂ (two_up h₁ h))

theorem fixed : pol5 (pol3 (pol2 (2*ζ.re))) = 2*ρ.re := by
  rw [← twice (prim.norm'_eq_one (by decide)),← thrice (un 2),← pow_mul,
    ← fifth (un _),← pow_mul,show 2*3*5=30 by decide,thirtieth]

theorem isolate : |(B:ℝ)*(2*ζ.re) - base| ≤ 1 := by
  have ha : 49/25 ≤ 2*ζ.re := by simpa using near (k:=1) (by decide)
  have hb : 49/25 ≤ pol2 (2*ζ.re) := by
    rw [← twice (prim.norm'_eq_one (by decide))]
    exact near (by decide)
  have hc : 49/25 ≤ pol3 (pol2 (2*ζ.re)) := by
    rw [← twice (prim.norm'_eq_one (by decide)),← thrice (un 2),← pow_mul]
    exact near (by decide)
  have hr := abs_le.mp main.range
  have hlo : (base:ℝ)/B < 2*ζ.re := by
    by_contra! hl
    have h₁ := rising30 ha hb hc hl
    rw [fixed] at h₁
    have h₂ : (big:ℝ)*pol5 (pol3 (pol2 ((base:ℝ)/B))) < (double:ℝ)-1 := by
      norm_num [pol5,pol3,pol2,big,double,base,B]
    have hp : 0<(big:ℝ) := by norm_num [big]
    linarith only [hr.1,h₂,mul_le_mul_of_nonneg_left h₁ hp.le]
  have hhi : 2*ζ.re < ((base:ℝ)+1)/B := by
    by_contra! hu
    have h₁ := rising30 (by norm_num [base,B]) (by norm_num [base,B,pol2])
      (by norm_num [base,B,pol2,pol3]) hu
    rw [fixed] at h₁
    have h₂ : (double:ℝ)+1 < (big:ℝ)*pol5 (pol3 (pol2 (((base:ℝ)+1)/B))) := by
      norm_num [pol5,pol3,pol2,big,double,base,B]
    have hp : 0<(big:ℝ) := by norm_num [big]
    linarith only [hr.2,h₂,mul_le_mul_of_nonneg_left h₁ hp.le]
  rw [div_lt_iff₀ Bpos] at hlo
  rw [lt_div_iff₀ Bpos] at hhi
  rw [abs_le]
  constructor <;> linarith only [hlo,hhi]

end Hepta.Fine
