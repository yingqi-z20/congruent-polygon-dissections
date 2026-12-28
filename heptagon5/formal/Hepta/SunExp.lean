module
public import Hepta.SunOdd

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


def coeff (U V : ℝ) (j : ℤ) := if j=2 then U/V else if j=3 then U^2 else
  if j=4 then U else if j=5 then (1:ℝ) else 0

def expression (P : ℤ → ℝ) (j : ℤ) (U V E : ℝ) :=
  (P ((j+1)%6)*(E*U)-P ((-(j+1))%6)/(E*U))+
  (P ((j-2)%6)*(E*V)-P ((-(j-2))%6)/(E*V))-
  (P (j%6)*E-P ((-j)%6)/E)

theorem weights {U V E : ℝ} (hu : 0<U) (he : 0<E) (hz : U^2*V=2) :
    let P := coeff U V
    expression P 1 U V E=(U^2/V+V)*E ∧
    expression P 2 U V E=(U/V)*E ∧
    expression P 3 U V E=0 ∧
    expression P 4 U V E=U*E := by
  have ve : V=2/U^2 := (eq_div_iff (by positivity)).mpr (by linarith)
  rw [ve]
  norm_num [expression,coeff]
  repeat' first | apply And.intro | (field_simp;ring1)

variable (w : Sixth x b s)
include w

theorem sign {L : ℝ} (hl : Real.exp (L*(2*x-b))=2) {j : ℤ} (ht : Near t j)
    (hj : 1≤j ∧ j≤4) :
    let P := coeff (Real.exp (L*(x-1/6))) (Real.exp (L*(1/3-b)))
    let r := test x b (odd P L) (tick t)
    0≤r ∧ (j=2 → 0<r) := by
  let U := Real.exp (L*(x-1/6))
  let V := Real.exp (L*(1/3-b))
  have hu : 0<U := Real.exp_pos _
  have hv : 0<V := Real.exp_pos _
  have hz : U^2*V=2 := by
    unfold U V
    rw [sq,← Real.exp_add,← Real.exp_add,← hl]
    congr 1;ring
  let E := Real.exp (L*(t-j/6))
  have he : 0<E := Real.exp_pos _
  obtain ⟨h₁,h₂,h₃,h₄⟩ := weights hu he hz
  have hs := w.evaluate (coeff U V) L ht
  change test x b (odd (coeff U V) L) (tick t)=expression (coeff U V) j U V E at hs
  change 0≤test x b (odd (coeff U V) L) (tick t) ∧ (j=2 → 0<test x b (odd (coeff U V) L) (tick t))
  rw [hs]
  rcases (show j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with rfl|rfl|rfl|rfl
  · rw [h₁];exact ⟨by positivity,by intro h;omega⟩
  · rw [h₂];exact ⟨by positivity,fun _ => by positivity⟩
  · rw [h₃];norm_num
  rw [h₄];exact ⟨by positivity,by intro h;omega⟩

end Sixth
end Track
end Hepta.Sun

