module
public import Hepta.BowProof

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub.Bar
open Complex Jet
open scoped ComplexConjugate

open Gr
variable {M : Hub} (B : M.Bar) {j k : ℕ}

open scoped Classical
open Bow

open Gap

open Mix Q42
open Filter hiding pi
open Real (pi)

variable {x y : ℝ}


def Verified : Prop :=
  Bow.Closed ⟨1,2,false⟩ ∧ Bow.Closed ⟨1,-2,false⟩ ∧
  Bow.Closed ⟨2,4,false⟩ ∧ Bow.Closed ⟨2,-4,false⟩ ∧
  Bow.Closed ⟨2,4,true⟩ ∧ Bow.Closed ⟨2,-4,true⟩

theorem impossible (hv : Verified) (B : M.Bar) : False := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hv
  apply B.blocked
  unfold job
  cases hs : B.special
  · rcases B.pose.chord.size with hm|hm <;> rw [hm] <;> split
    · exact h₁
    · exact h₂
    · exact h₃
    exact h₄
  rw [(B.half hs).1]
  split
  · exact h₅
  exact h₆

end Hepta.Mirror.Hub.Bar

namespace Hepta.Mirror.Hub

theorem positive_of_bow {M : Hub} (hr : M.rev=true) (hn : ¬M.AP) (hv : Bar.Verified) : 0<M.c := by
  obtain ⟨N,x,y,_,hc,a⟩ := M.normalize_mix hr hn
  rcases lt_or_gt_of_ne M.not_origin with h|h
  · obtain ⟨B⟩ := a.negative_bar (hc.symm ▸ h)
    exact (Bar.impossible hv B).elim
  exact h

end Hepta.Mirror.Hub

