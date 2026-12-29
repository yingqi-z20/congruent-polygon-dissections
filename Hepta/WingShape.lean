module
public import Hepta.WingRate

@[expose] public section
namespace Hepta.Pack.Wing
open Complex Q42 Jet Diagram
open scoped ComplexConjugate

namespace Checked
variable {s : Plan} {L : Layout 7} {z : ℂ} {h : Pose L z s.row} (a : Checked s h)
include a

theorem pair {j} (hj : s.pairTest j) : h.diag.PairWindow j := by
  rw [Plan.pairTest,decide_eq_true_eq] at hj
  obtain ⟨a0,a1,a2,a3,a4,a5,a6⟩ := hj
  exact ⟨h.axis,a.no a0,a.no a1,a.yes a2,a.no a3,a.yes a4,a.no a5,a.no a6⟩

theorem trio {j} (hj : s.trioTest j) : h.diag.TrioWindow j := by
  rw [Plan.trioTest,decide_eq_true_eq] at hj
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7⟩ := hj
  exact ⟨h.axis,a.no a0,a.no a1,a.yes a2,a.no a3,a.yes a4,a.yes a5,a.no a6,a.no a7⟩

theorem sectors : h.diag.Split s.b := by
  have he := a.shape
  simp only [Plan.shape,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨⟨⟨c,l⟩,r⟩,t⟩,hE⟩,_⟩,_⟩,_⟩ := he
  refine ⟨a.pair c,a.pair l,a.pair r,a.trio t,fun n e => ?_⟩
  rw [show 8=4*groups 42 by unfold groups; decide]
  apply e.lower h.realizes (by decide) h.axis
  intro i hi
  cases ht : s.row.active i.val
  · exact (a.no ht hi).elim
  exact ⟨(a.yes ht).2,List.mem_map.mp (hE i ht)⟩

theorem moments : h.diag.linear s.lin=0 ∧ h.diag.launch s.quad=0 := by
  have he := a.shape
  simp only [Plan.shape,Plan.input,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨⟨_,hl⟩,hq⟩,l0,l1,q0,q1,q2⟩ := he
  obtain ⟨_,_,_,u⟩ := h.fire hl
  obtain ⟨_,_,_,v⟩ := h.fire hq
  exact ⟨u.first (a.no l0) (a.yes l1).1,v.second (a.no q0) (a.no q1) (a.yes q2).1⟩

end Checked
end Hepta.Pack.Wing

