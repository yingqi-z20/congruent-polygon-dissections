module
public import Hepta.Pay84

@[expose] public section
namespace Hepta.Q84
open Complex Jet
open scoped ComplexConjugate

open Mirror Finset
noncomputable section

namespace Placement84
variable {G : Mirror.Frame} {z : ℂ} {r : Job} (h : Placement84 G z r)

include h
theorem cost (hr : r ∈ jobs) (B : List Block) (hb : B ⊆ r.blocks) :
    ∃ S : List Block, S.Sublist B ∧ (∀ b ∈ S, Block.Holds G.D b) ∧
      G.D.Observe (B.flatMap Block.slots) (S.length+(B.map Block.extra).sum) := by
  induction B with
  | nil => exact ⟨[],.slnil,by simp,Diagram.Observe.full _ []⟩
  | cons b B ih =>
    obtain ⟨S,hs,hv,ho⟩ := ih (fun a ha => hb (List.mem_cons_of_mem _ ha))
    by_cases hd : G.D.Observe b.slots b.extra
    · refine ⟨S,hs.cons b,hv,?_⟩
      rw [List.flatMap_cons,List.map_cons,List.sum_cons]
      exact (hd.append ho).weaken (by omega)
    have ht := Block.compel G.axis h.pivot (h.sharp hr) b
      ((plan_valid r hr).2.2.1 b (hb (by simp))) hd
    refine ⟨b::S,hs.cons_cons b,by simpa using And.intro ht hv,?_⟩
    rw [List.flatMap_cons,List.map_cons,List.sum_cons,List.length_cons]
    have he : b.slots.length = 1+b.extra := by cases b <;> rfl
    exact ((Diagram.Observe.full G.D b.slots).append ho).weaken (by omega)

theorem seven (hr : r ∈ jobs) :
    ∃ S ∈ r.blocks.sublistsLen 7, ∀ b ∈ S, Block.Holds G.D b := by
  obtain ⟨S,hs,hv,ho⟩ := h.cost hr _ (List.Subset.refl r.blocks)
  obtain ⟨h₁,h₂,_⟩ := plan_valid r hr
  rw [h₁,h₂] at ho
  have := h.lower hr ho
  exact ⟨S.take 7,List.mem_sublistsLen.mpr
    ⟨(List.take_sublist _ _).trans hs,List.length_take_of_le (by omega)⟩,
    fun b hb => hv b ((List.take_sublist _ _).subset hb)⟩

theorem edge (hr : r ∈ jobs) : G.D.linear r.edge = 0 := by
  obtain ⟨_,_,_,hd,ho,hl,hn,hs⟩ := plan_valid r hr
  obtain ⟨v,u,y,hf⟩ := G.fire (.inr ⟨hd,ho⟩)
  exact hf.first (mt (h.sharp hr (by omega : r.edge<84)).mp hn) ((h.sharp hr hl).mpr hs)

end Placement84
end
end Hepta.Q84

