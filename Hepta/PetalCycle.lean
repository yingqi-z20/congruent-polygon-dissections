module
public import Hepta.PetalAngle

@[expose] public section
noncomputable section
namespace Hepta.Petal
open Complex
open scoped ComplexConjugate


open Q42

namespace Fan
variable {L : Layout 7} (F : Fan L 3)

/-- A cyclic permutation changes the phase by a third of a turn. -/
def cycle (hr : F.rev = false) : Fan L 3 where
  pos := by decide
  η := F.η
  unit := F.unit
  cyc := F.cyc
  g := L.f (F.perm 3)
  c := F.c
  rev := false
  perm := ((Equiv.swap 2 3).trans (Equiv.swap 3 4 : Equiv.Perm (Fin 5))).trans F.perm
  single x := F.single x
  paired x := F.paired x
  before x := by
    change L.f (F.perm 4) x = _
    rw [F.middle,hr,swapConj_false,F.after,add_sub_cancel_left,← mul_assoc,← pow_succ,F.cyc,
      one_mul,add_sub_cancel]
  after x := by
    change L.f (F.perm 2) x = _
    rw [F.before,F.after,add_sub_cancel_left,← mul_assoc,← pow_two]
  middle _ := rfl

theorem cycle_slope (hr : F.rev = false) {u : ℂ}
    (hg : ∀ x, F.g x = F.g 0 + u*x) (x : ℂ) :
    (F.cycle hr).g x = (F.cycle hr).g 0 + F.η*u*x := by
  change L.f (F.perm 3) x = L.f (F.perm 3) 0 + _
  rw [F.after,F.after,hg x]; ring

end Fan
end Hepta.Petal
