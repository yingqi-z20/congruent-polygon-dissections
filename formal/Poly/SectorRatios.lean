module

public import Poly.SectorNecessary
public import Poly.SectorPositive

@[expose] public section

/-! The classification in the open interval from one to two parts
per side for the real-shift sector model of `even6/sector/README.md`. -/
namespace Poly.Lift

theorem model_iff_ratios {n k : ℕ} (hn : 4 ≤ n) (he : Even n) (hl : n < k) (hu : k < 2*n) :
    Model n k ↔ 2*k = 3*n ∨ 3*k = 5*n :=
  ⟨fun hm => hm.ratios hl hu,model_of_ratios hn he⟩

end Poly.Lift
