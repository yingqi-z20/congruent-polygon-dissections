module
public import Hepta.All3
public import Hepta.ThreeForm

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}


theorem not_three : F.h ≠ 3 := by
  intro hh
  obtain ⟨L,M,h⟩ := F.triad hh
  exact Arc.block3 Arc.proved3 h.fan rfl M.root (Circle.norm_coe _) h.slope_g

end Hepta.Mirror.Frame

