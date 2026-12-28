module
public import Hepta.Equations84

@[expose] public section
namespace Hepta.Q84
open Complex Jet
open scoped ComplexConjugate

open Mirror

def Ticket (r : Job) (i : ℕ) : Prop :=
  ∃ T : Table, T.test (r.system (((r.blocks.sublistsLen 7)[i]?).getD []))=true

def Solved (r : Job) : Prop := ∀ i, i < (r.blocks.sublistsLen 7).length → Ticket r i

theorem Solved.excludes {r : Job} (hs : Solved r) (hr : r∈jobs)
    {G : Mirror.Frame} {z : ℂ} (h : Placement84 G z r) : False := by
  obtain ⟨S,hm,he⟩ := h.witness hr
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hm
  obtain ⟨T,ht⟩ := hs i hi
  rw [List.getElem?_eq_getElem hi,Option.getD_some] at ht
  exact h.nonzero (Table.sound h.prim he ht)

end Hepta.Q84

