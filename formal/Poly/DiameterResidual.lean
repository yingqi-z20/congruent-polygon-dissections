module

public import Poly.DiameterLine
public import Poly.DiameterValue

@[expose] public section

/-! One direction at a time, subtract two integral determinant terms
and the point correction. The residual valuation is invariant under
translations by algebraic integers, even at non-algebraic endpoints. -/

noncomputable section
namespace Poly.Diam.Reps
open Hepta Set Complex Function Denom
open scoped ComplexConjugate

variable {n : ℕ} (R : Reps n) {d s : ℂ}

/-- The line and point lifts contribute only algebraic integers. -/
def localInt (d z : ℂ) : ℂ :=
  wedge (lineShift d z) (z - R.c z) +
    wedge (lineShift d z - (z - R.c z)) (lineShift d (R.c z))

theorem localInt_intg (d z : ℂ) : Intg (R.localInt d z) :=
  (wedge_intg (lineShift_intg d z) (R.diff z)).add
    (wedge_intg ((lineShift_intg d z).sub (R.diff z)) (lineShift_intg d _))

def residual (d z : ℂ) : ℂ :=
  areaWeight d z - wedge z (R.c z) - R.localInt d z

/-- The increment depends on the line alone. In the proof, the lifted
shift minus the given shift is parallel to the line. -/
theorem residual_change (d z : ℂ) (hs : Intg s) :
    R.residual d (z+s) - R.residual d z =
      wedge (foot d z) s + wedge (foot d s - s) (foot d z) + wedge (foot d s) s -
      wedge (lineShift d (z+s) - lineShift d z - s) (foot d (lineShift d z)) -
      wedge (lineShift d (z+s)) s := by
  have hh : foot d (lineShift d (z+s) - lineShift d z - s) = 0 := by
    rw [foot_sub, foot_sub, lineShift_add d z hs]
    abel
  have hpar := wedge_of_parallel hh (z - R.c z + lineShift d (R.c z))
  rw [R.lineShift_c d z] at hpar
  have ha := areaWeight_shift d z s
  simp only [residual, localInt, R.shift z s hs, wedge_add_left, wedge_add_right,
    wedge_sub_left, wedge_sub_right] at hpar ha ⊢
  linear_combination ha - hpar

theorem residual_stable (hd : d ≠ 0) : Stable (ev d (R.residual d)) := by
  apply ev_stable hd
  intro t ht a b hab
  have hf := foot_same hd hab
  have hft : foot d (a+t) = foot d (b+t) := by rw [foot_add, foot_add, hf]
  rw [R.residual_change _ _ ht, R.residual_change _ _ ht, hf, lineShift_same hf,
    lineShift_same hft]

theorem residual_intg (hd : d ≠ 0) (z : ℂ) (hz : Intg z) :
    R.residual d z = wedge (foot d z - lineShift d z) (foot d z) := by
  have hf : foot d (lineShift d z) = foot d z := by
    simpa only [zero_add, lineShift_zero, foot_zero] using lineShift_add d 0 hz
  have hp : foot d (foot d z - lineShift d z) = 0 := by
    rw [foot_sub, foot_idem hd, hf, sub_self]
  rw [← wedge_of_parallel hp z]
  simp only [residual, localInt, R.vanishes hz, lineShift_zero, wedge_zero_right,
    sub_zero, add_zero, areaWeight, wedge_sub_left]

theorem residual_same (hd : d ≠ 0) {a b : ℂ} (ha : Intg a) (hb : Intg b)
    (he : foot d a = foot d b) : R.residual d a = R.residual d b := by
  rw [R.residual_intg hd a ha, R.residual_intg hd b hb, he, lineShift_same he]

/-- The corrected area weight differs from the stable residual by a
controlled value at every point, with no assumption on the coordinates. -/
theorem residual_good (d z : ℂ) :
    (areaWeight d z - R.correction z) - R.residual d z ∈ budget n := by
  rw [residual, show areaWeight d z - R.correction z -
    (areaWeight d z - wedge z (R.c z) - R.localInt d z) =
      wedge z (R.c z) - R.correction z + R.localInt d z by abel]
  exact (budget n).add_mem (R.correction_good z) (good_intg n (R.localInt_intg d z))

end Poly.Diam.Reps
