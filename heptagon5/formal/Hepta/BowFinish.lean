module
public import Hepta.ArchAll
public import Hepta.BowSeal
public import Hepta.ProgressAll
public import Hepta.SunReduced

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hub) {j k : ℕ}


theorem Bar.verified : Bar.Verified :=
  ⟨Bow.ArchB1P0,Bow.ArchB1N0,Bow.ArchB2P0,Bow.ArchB2N0,Bow.ArchB2P1,Bow.ArchB2N1⟩

theorem positive_center : 0<M.c := positive_of_bow M.forced_mixed M.not_AP Bar.verified

theorem reduced :
    ∃ (N : Hub) (x y : ℝ), N.h=M.h ∧ N.c=M.c ∧ N.Normal x y ∧
    ((x+y=1/2 ∧ 1/7<x ∧ x<1/6 ∧ ¬N.E 64 0 ∧
      ∃ s, N.Strip s ∧ 2*x-2/7<s ∧ s+x<3/14) ∨
    (x<1/21 ∧ 4/5<y ∧ (x=5*y-4 ∨ y=5/6))) := by
  obtain ⟨N,x,y,hh,hc,a⟩ := M.normalize_mix M.forced_mixed M.not_AP
  exact ⟨N,x,y,hh,hc,a,a.half_or_narrow N.positive_center⟩

end Hepta.Mirror.Hub

