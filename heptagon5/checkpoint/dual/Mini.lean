import Hepta.OffInput

/- One real leaf of Dual06Part0018. Everything needed for the example is here
   except the general soundness theorems. The hypotheses are local to this
   branch. Only the joined sector concludes with an empty list of signs. -/

namespace Hepta.Offset.Dual.Example
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def a841 : Clause 6 :=
  clause 6 (script 3 0 0 23457725898930565428407733852695) (by decide +kernel)
def a1355 : Clause 6 :=
  clause 6 (script 1 0 0 1089158792741520268276632461238970814831128) (by decide +kernel)

def signs : List Sign :=
  [(a841.select 4).lo, (a841.select 1).hi, (a841.select 3).hi,
   (a1355.select 6).lo, (a1355.select 5).hi]

def code : ℕ :=
  1265491711099044678199455785657506026741094505475882837095131111427

/-- Each triple gives the index of a constraint and its two endpoint weights. -/
example : unpack code =
    [⟨0,4294967294,4201264413⟩, ⟨2,2069718246,1906803988⟩, ⟨3,2969054235,3225671373⟩] := by
  rfl

theorem real_leaf : Closed 6 .first signs :=
  Tree.sound (stop code) (by decide +kernel)

/-- Setting the last multiplier to zero makes this particular check fail. -/
example : (Tree.endRay (s:=6)
    [⟨0,4294967294,4201264413⟩, ⟨2,2069718246,1906803988⟩, ⟨3,0,0⟩]).check .first signs = false := by
  decide +kernel

#print axioms real_leaf
end Hepta.Offset.Dual.Example
