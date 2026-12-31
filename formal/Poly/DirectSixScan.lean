module

public import Poly.DirectSixFast

@[expose] public section

/-!
# The finite order-thirty test

Each collision determines t = ax + by + cz. The tests cover all projective
triples in the affine chart (1,y,z), the line (0,1,z), and the point (0,0,1).
-/

namespace Poly.DirectSix.Series.Gaps

def a : Fin 6 → ℕ := ![21,31,54,60,9,43]
def b : Fin 6 → ℕ := ![44,60,2,21,26,43]
def c : Fin 6 → ℕ := ![60,34,2,44,9,12]

def fourth (l : Fin 6) (x y z : ℕ) : ℕ := (a l * x + b l * y + c l * z) % 61

abbrev PlaneTest (l : Fin 6) : Prop :=
  (∀ y z : Fin 61, passes (score 1 y z (fourth l 1 y z)) = true) ∧
  (∀ z : Fin 61, passes (score 0 1 z (fourth l 0 1 z)) = true) ∧
  passes (score 0 0 1 (fourth l 0 0 1)) = true

set_option maxRecDepth 5000
set_option maxHeartbeats 12000000

private theorem test0 : PlaneTest 0 := by decide +kernel
private theorem test1 : PlaneTest 1 := by decide +kernel
private theorem test2 : PlaneTest 2 := by decide +kernel
private theorem test3 : PlaneTest 3 := by decide +kernel
private theorem test4 : PlaneTest 4 := by decide +kernel
private theorem test5 : PlaneTest 5 := by decide +kernel

theorem planes (l : Fin 6) : PlaneTest l := by
  fin_cases l
  · exact test0
  · exact test1
  · exact test2
  · exact test3
  · exact test4
  · exact test5

end Poly.DirectSix.Series.Gaps
