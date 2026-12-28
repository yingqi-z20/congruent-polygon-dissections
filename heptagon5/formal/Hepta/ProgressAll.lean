module
public import Hepta.AllFine9
public import Hepta.AllFine12
public import Hepta.AllFine15
public import Hepta.AllFine18
public import Hepta.ProgressFan
public import Hepta.GapCycle

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hub) {j k : ℕ}


theorem not_AP : ¬M.AP := by
  intro ha
  apply M.ap_block ha
  rcases M.ap_small ha with he|he|he|he
  · rw [he];exact Fine.all9
  · rw [he];exact Fine.all12
  · rw [he];exact Fine.all15
  rw [he];exact Fine.all18

theorem forced_mixed : M.rev=true := by
  cases he : M.rev with
  | false => exact False.elim (M.not_AP (M.direct_ap he))
  | true => rfl

end Hepta.Mirror.Hub

