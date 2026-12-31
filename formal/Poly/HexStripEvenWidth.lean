module

public import Poly.HexStripPath

@[expose] public section

/-! Even sweep width. The two neighboring trace lengths are even,
so each neighboring coordinate separately stays even at crossings.
This strengthens the signed-sum invariant in the manuscript. -/

noncomputable section
namespace Poly.HexStrip.Rows
open Set Hepta HexArrows

variable {k m : ℕ} {R : Rows 4 k m} {D : R.PerpData}

structure EvenData (D : R.PerpData) extends Lattice D where
  h : ¬ 8 ∣ k
  hH : D.H % 4 = 2
  hL : Odd D.L

namespace EvenData
variable (E : EvenData D)

include E

theorem half_grid {x : ℝ} {N : ℕ} (he : (D.M : ℝ)*x = N) (hn : Even N) :
    x ∈ grid (D.M/2) := by
  have hm := D.M_mod E.h
  have e : ((D.M/2:ℕ):ℝ) * 2 = D.M := by exact_mod_cast (show D.M/2 * 2 = D.M by omega)
  obtain ⟨a,rfl⟩ := hn
  refine ⟨a,?_⟩
  push_cast at he ⊢
  linear_combination (he + x * e)/2

theorem even_point {z : ℂ} {j : Dir} (he : R.X z j ∈ grid (D.M/2)) :
    Even (D.point z j) := by
  obtain ⟨a,ha⟩ := he
  have hm := D.M_mod E.h
  have e : ((D.M/2:ℕ):ℝ) * 2 = D.M := by exact_mod_cast (show D.M/2 * 2 = D.M by omega)
  have hf : (D.M:ℝ)*R.X z j = ((a+a:ℤ):ℝ) := by
    push_cast
    linear_combination 2*ha - R.X z j*e
  exact ⟨a,by rw [PerpData.point,hf,Int.floor_intCast]⟩

theorem half_amount (s : Fin k) {j : Dir} (hj : adj (R.axis s) j) :
    R.amount s j ∈ grid (D.M/2) := by
  have hw := E.toLattice.amount s j
  have ⟨h₁,h₃⟩ := E.toLattice.even_adj E.h E.hL
  rcases (adjacent_iff ..).mp hj with hj|hj
  · rw [hj,show -(1:Dir) = 3 by decide] at hw
    split at hw
    · exact E.half_grid hw h₃
    · exact E.half_grid hw h₁
  · rw [hj,show -(3:Dir) = 1 by decide] at hw
    split at hw
    · exact E.half_grid hw h₁
    · exact E.half_grid hw h₃

theorem half_section {i j : Dir} (hj : adj i j) :
    R.Section i (fun z => R.X z j ∈ grid (D.M/2)) := by
  have hh : Even D.H := Nat.even_iff.mpr (by have := E.hH; omega)
  have hw := E.half_grid D.width_eq hh
  let c (t : Dir) : ℝ := if t = j then 1 else 0
  have e (z : ℂ) : R.score c z = R.X z j := by simp [score,c,X]
  simp_rw [← e]
  apply R.linear_section
  · simp [c,adj_ne hj]
  · intro t; unfold c; split; exact OnGrid.one _; exact (grid _).zero_mem
  · intro t; unfold c; split <;> simp [hw]
  · intro s hs
    simp only [c,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
    have ha := E.half_amount s (show adj (R.axis s) j from hs ▸ hj)
    rw [← R.run_abs] at ha
    rcases le_total 0 (R.run s j) with h|h
    · rwa [abs_of_nonneg h] at ha
    · rwa [abs_of_nonpos h,(grid _).neg_mem_iff] at ha

theorem even_ends (s : Fin k) {j : Dir} (h : adj (R.axis s) j) :
    Even (D.pos s 0 j) ∧ Even (D.pos s m j) := by
  have ht := E.half_section h
  rw [PerpData.pos,PerpData.pos,R.vertex_zero,R.vertex_last]
  exact ⟨E.even_point (ht.base rfl),E.even_point ((ht.along s rfl).2.1.mpr (ht.base rfl))⟩

theorem even_leg (s : Fin k) (l : Fin m) {j : Dir} (h : adj (R.A.V (s,l)) j) :
    Even (D.pos s l.val j) ∧ Even (D.pos s (l.val+1) j) := by
  have ht := E.half_section h
  rw [PerpData.pos,PerpData.pos,R.vertex_next,R.vertex_at]
  exact ⟨E.even_point (ht.leg_start rfl),
    E.even_point ((ht.across s l rfl).1.mpr (ht.leg_start rfl))⟩

theorem fixed_axis (s : Fin k) (t : ℕ) :
    D.pos s t (R.axis s) = D.pos s 0 (R.axis s) := by
  by_cases ht : t ≤ m
  · induction t with
    | zero => rfl
    | succ t ih =>
      rw [E.toLattice.pos_next s ⟨t,ht⟩,move,ite_eq_right (R.leg_ne _ _),add_zero,ih (by omega)]
  · have h : D.pos s t = D.pos s m := by
      rw [PerpData.pos,PerpData.pos,R.vertex_last,vertex,dite_eq_right (by omega)]
    rw [h]
    have hl := R.last.isLt
    have he : m = R.last.val+1 := by simp only [last]; omega
    rw [show D.pos s m = D.pos s (R.last.val+1) by rw [← he],
      E.toLattice.pos_next,move,ite_eq_right (R.leg_ne _ _),add_zero]
    rw [PerpData.pos,PerpData.pos,R.vertex_zero,R.vertex_at,PerpData.point,PerpData.point]
    simp only [X,Paving.lift,R.fixed]
    rfl

theorem even_axis (s : Fin k) (t : ℕ) : Even (D.pos s t (R.axis s)) := by
  obtain ⟨l,hl⟩ := R.adj_leg s
  have ha := adj_symm ((R.leg_case s l).resolve_right hl)
  rw [E.fixed_axis,← E.fixed_axis s l.val]
  exact (E.even_leg s l ha).1

theorem even_opposite (s : Fin k) (l : Fin m) (ha : adj (R.axis s) (R.A.V (s,l))) :
    Even (D.pos s l.val (R.axis s + 2)) ∧ Even (D.pos s (l.val+1) (R.axis s + 2)) := by
  exact E.even_leg s l ((show ∀ i j : Dir, adj i j → adj j (i+2) by decide) _ _ ha)

end EvenData
end Poly.HexStrip.Rows
