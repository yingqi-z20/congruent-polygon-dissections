/- Numeric cross-check for the sample in checkpoint/dual/Mini.lean.
Uses the actual sector clauses. The private subproof goal0049x12 in
Dual06Part0018.lean takes the high side at a841.select 1, then the low
side at a841.select 4. This checks the resulting leaf under five signs.
Run from formal/ after building Hepta.Dual06Part0018. -/
import Hepta.Dual06Part0018

namespace Hepta.Offset.Dual.ReviewLeaf
open S6
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def signs : List Sign :=
  [(a841.select 4).lo,(a841.select 1).hi,(a841.select 3).hi,
   (a1355.select 6).lo,(a1355.select 5).hi]

def code : ℕ :=
  1265491711099044678199455785657506026741094505475882837095131111427

def termsAt (x y : ℕ) : Ray :=
  [⟨0,4294967294,4201264413⟩, ⟨2,2069718246,1906803988⟩, ⟨3,x,y⟩]

example : unpack code = termsAt 2969054235 3225671373 := by rfl

def scores (w : Ray) : ℤ × ℤ × ℤ :=
  let q := sum (signs.map (Sign.bound .first)) w
  (q.l.floor, q.m.floor, q.r.floor)

theorem original : scores (unpack code) =
    (990292164387080708694016, 2170120604832957994598400, 1596022781832287133188096) := by
  decide +kernel

theorem changed : scores (termsAt 0 0) =
    (-36013851252405604244914176, -74655831096760742557728768, -38568799569892839065157632) := by
  decide +kernel

theorem rejects_change :
    (Tree.endRay (s:=6) (termsAt 0 0)).check .first signs = false := by
  decide +kernel

theorem original_closes : Closed 6 .first signs :=
  Tree.sound (stop code) (by decide +kernel)

#print axioms original
#print axioms changed
#print axioms rejects_change
#print axioms original_closes

end Hepta.Offset.Dual.ReviewLeaf
