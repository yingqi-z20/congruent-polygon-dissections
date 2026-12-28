module
public import Hepta.SunSix

@[expose] public section
noncomputable section
namespace Hepta.Sun
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42 Gap Mix.Play


namespace Track
variable {h : ℕ} {x b s t u : ℝ} (D : Track h x b s)

namespace Sixth


def base (P : ℤ → ℝ) (L : ℝ) (d : Circle) :=
  let j := ⌊6*val d+1/2⌋
  P (j%6)*Real.exp (L*(val d-j/6))

theorem base_at (P : ℤ → ℝ) (L t : ℝ) (j : ℤ) (ht : |t-j/6|<1/12) :
    base P L (tick t)=P (j%6)*Real.exp (L*(t-j/6)) := by
  let r := val (tick t)
  obtain ⟨n,hn⟩ := tick_iff.mp (show tick (r-t)=1 by
    rw [tick_sub,show tick r=tick t from (val_range _).2.2,div_self'])
  have hj : ⌊6*r+1/2⌋=j+6*n := by
    rw [Int.floor_eq_iff]
    rw [abs_lt] at ht
    push_cast
    constructor <;> linarith
  change P (⌊6*r+1/2⌋%6)*Real.exp (L*(r-(⌊6*r+1/2⌋:ℝ)/6))=_
  rw [hj,show (j+6*n)%6=j%6 by omega]
  congr 3
  push_cast
  linarith

def odd (P : ℤ → ℝ) (L : ℝ) (d : Circle) := base P L d-base P L d⁻¹

theorem anti (P : ℤ → ℝ) (L : ℝ) (d : Circle) : odd P L d⁻¹= -odd P L d := by
  simp [odd]

theorem odd_at (P : ℤ → ℝ) (L t : ℝ) (j : ℤ) (ht : |t-j/6|<1/12) :
    odd P L (tick t)=P (j%6)*Real.exp (L*(t-j/6))-P ((-j)%6)/Real.exp (L*(t-j/6)) := by
  have hh : |-t-(-j:ℤ)/6|<(1:ℝ)/12 := by
    push_cast
    rwa [show -t- -j/6= -(t-j/6) by ring,abs_neg]
  rw [odd,← tick_neg,base_at P L t j ht,base_at P L (-t) (-j) hh,
    show L*(-t-(-j:ℤ)/6)= -(L*(t-j/6)) by push_cast;ring,
    Real.exp_neg]
  simp only [div_eq_mul_inv]

variable {j : ℤ} (w : Sixth x b s)
include w in
theorem evaluate (P : ℤ → ℝ) (L : ℝ) (ht : Near t j) :
    let E := Real.exp (L*(t-j/6))
    let U := Real.exp (L*(x-1/6))
    let V := Real.exp (L*(1/3-b))
    test x b (odd P L) (tick t) =
      (P ((j+1)%6)*(E*U)-P ((-(j+1))%6)/(E*U))+
      (P ((j-2)%6)*(E*V)-P ((-(j-2))%6)/(E*V))-
      (P (j%6)*E-P ((-j)%6)/E) := by
  obtain ⟨hx,hx',hb,hb',_,_⟩ := w
  rw [Near,abs_lt] at ht
  dsimp only
  rw [test_tick,odd_at P L _ (j+1) (by rw [abs_lt];push_cast;constructor <;> linarith),
    odd_at P L _ (j-2) (by rw [abs_lt];push_cast;constructor <;> linarith),
    odd_at P L _ j (by rw [abs_lt];constructor <;> linarith),
    show L*(t+x-((j+1:ℤ):ℝ)/6)=L*(t-j/6)+L*(x-1/6) by push_cast;ring,
    show L*(t-b-((j-2:ℤ):ℝ)/6)=L*(t-j/6)+L*(1/3-b) by push_cast;ring,
    Real.exp_add,Real.exp_add]

end Sixth
end Track
end Hepta.Sun

