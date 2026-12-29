module
public import Hepta.Panel84

@[expose] public section
namespace Hepta.Q84
open Complex Jet
open scoped ComplexConjugate

open Mirror
inductive Block where
 | solo (j : ℕ)
 | up (j : ℕ)
 | down (j : ℕ)
 | pair (j : ℕ)
 deriving DecidableEq

def Job.blocks (r : Job) : List Block :=
  r.singles.map .solo ++ (if r.contact=0 then [] else [.up r.contact,.down (r.contact-1)])
    ++ [.pair r.doublet]

namespace Block

def slots : Block → List ℕ
  | .solo j => [j+2]
  | .up j => [j]
  | .down j => [j+2]
  | .pair j => [j+2,j+4]

def extra : Block → ℕ
  | .pair _ => 1
  | _ => 0

def ok (s : List ℕ) : Block → Bool
  | .solo j => decide (j+4<84 ∧ j ∉ s ∧ j+1 ∉ s ∧ j+2 ∈ s ∧ j+3 ∉ s ∧ j+4 ∉ s)
  | .up j => decide (j+2<84 ∧ j+1 ∈ s ∧ j+2 ∉ s)
  | .down j => decide (j+2<84 ∧ j ∉ s ∧ j+1 ∈ s)
  | .pair j => decide (j+6<84 ∧ j ∉ s ∧ j+1 ∉ s ∧ j+2 ∈ s ∧ j+3 ∉ s ∧
      j+4 ∈ s ∧ j+5 ∉ s ∧ j+6 ∉ s)

noncomputable section
variable {g : Fin 5 → Placement} {m : ℕ} (D : Diagram g m)
def Holds : Block → Prop
  | .solo j => D.skip j 0 (D.base (j+2)).R 0=0
  | .up j => (D.base (j+1)).left ((D.panel j 1 0).act (D.base j).R)=0
  | .down j => (D.base (j+1)).left ((D.panel (j+2) 0 1).act (D.base (j+2)).R)=0
  | .pair j => (D.relay j).vanishes

variable {D}
theorem paid {b : Block} (h : ¬ D.Observe b.slots b.extra) :
    ∃ u w y, D.Strand u w y ∧ ∃ i ∈ b.slots, u i false≠0 := by
  by_contra! he
  exact h ⟨[],by simp,fun u w y hv _ => he u w y hv⟩

theorem pair_paid {j} (h : ¬D.Observe [j+2,j+4] 1) :
    ∀ i ∈ [j+2,j+4], ∃ u w y, D.Strand u w y ∧ u i false=0 ∧
      ∃ k ∈ [j+2,j+4], u k false≠0 := by
  intro i _
  by_contra! he
  exact h ⟨[i],le_rfl,fun u w y hv hh => he u w y hv (hh i (by simp))⟩

end
end Block

set_option maxRecDepth 8192 in
theorem plan_valid : ∀ r ∈ jobs, r.blocks.flatMap Block.slots = r.half ∧
    (r.blocks.map Block.extra).sum=1 ∧ (∀ b ∈ r.blocks, Block.ok r.hits b = true) ∧
    7 ∣ r.edge ∧ Odd r.edge ∧ r.edge+1<84 ∧ r.edge ∉ r.hits ∧ r.edge+1 ∈ r.hits := by
  decide +kernel

end Hepta.Q84

