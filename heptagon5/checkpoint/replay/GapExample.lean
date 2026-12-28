/- The short strict inequality example of chapter 25. Compare the first branch
   of 'pick 0 true' and the second branch of its 'cut 2 0' in GapProof.plan.
   This file is a reader's exercise and is not imported by the proof. -/
import Hepta.GapRow

namespace Review.Gap
open Hepta.Gap

def cols : List Col := [source (refer [] 0) true 0]
def rows : List Row := high (refer cols 2) 0 :: start
def witness : SumCode := [(1,7),(2,7),(4,1),(0,1)]

theorem site_value : refer cols 2 = ⟨1,-1⟩ := by decide +kernel

theorem sum : total rows witness = ⟨0,0,0,0,true⟩ := by decide +kernel

theorem checked : (Tree.deny witness).check cols rows = true := by decide +kernel

theorem excluded (v : Params) : ¬ Satisfies v rows := by
  intro h
  exact reject (combine h witness) (by decide +kernel)

-- Relaxing every row removes the strict contradiction. This only tests the
-- given witness. Independently, the zero parameters satisfy the relaxed rows.
def relaxed := rows.map fun r => {r with strict := false}

theorem relaxedSum : total relaxed witness = ⟨0,0,0,0,false⟩ := by decide +kernel

theorem refuses : (Tree.deny witness).check cols relaxed = false := by decide +kernel

theorem zeroWorks : Satisfies ⟨0,0,0⟩ relaxed := by
  norm_num [Satisfies, relaxed, rows, start, high, site_value, Row.ok, Row.eval]

#print axioms site_value
#print axioms sum
#print axioms checked
#print axioms excluded
#print axioms relaxedSum
#print axioms refuses
#print axioms zeroWorks
end Review.Gap

