module
public import Hepta.TriadAlign
public import Hepta.PetalSix

@[expose] public section
noncomputable section
namespace Hepta.Triad
open Complex Jet
open scoped ComplexConjugate


open Q42 Pack

theorem four_done (i : ℕ) (hi : i ∈ [20,23,24,25]) : Blocked (row42 i) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact reject ⟨![0,1,2,4,3],0,13⟩ (by decide +kernel)
  · exact reject ⟨![0,3,1,4,2],0,12⟩ (by decide +kernel)
  · exact reject ⟨![0,1,2,4,3],0,12⟩ (by decide +kernel)
  · exact reject ⟨![3,1,0,4,2],6,12⟩ (by decide +kernel)

theorem two_left {L : Layout 7} (hp : L.Period 42) :
    ∃ (L' : Layout 7) (z : ℂ) (i : ℕ), (i=19 ∨ i=22) ∧ Pose L' z (row42 i) := by
  obtain ⟨T,z,i,hi,h⟩ := Petal.residual hp
  by_cases he : i=19 ∨ i=22
  · exact ⟨T,z,i,he,h⟩
  have hr : i ∈ [20,23,24,25] := by
    simp only [Petal.six_left,List.mem_cons,List.not_mem_nil,or_false] at hi ⊢
    tauto
  exact (four_done i hr h).elim

end Hepta.Triad

