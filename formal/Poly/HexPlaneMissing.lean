module

public import Poly.HexPlaneArithmetic

@[expose] public section

/-!
# The missing coordinate of a face

The weight along the chosen direction is multiplied by the indicator
of an off-grid lifted coordinate. On every parallel tile this indicator
is constant at the four vertices. The boundary has weight zero and any
off-grid parallel tile would contribute strictly negatively.
-/

noncomputable section
namespace Poly.HexArrows
open HexStrip Hepta Set

variable {ι : Type*} [Fintype ι] {T : Paving (2*3) ι} {A : T.Axes}
variable {p q r : ℕ} {i j : Axis}

def X (T : Paving (2*3) ι) (i : Axis) (z : ℂ) : ℝ := (T.coord le_rfl i).F z

open Classical in
private def off (r : ℕ) (x : ℝ) : ℝ := if OnGrid r x then 0 else 1

private theorem off_shift {x y : ℝ} (h : OnGrid r y) : off r (x+y) = off r x := by
  have hh : OnGrid r (x+y) ↔ OnGrid r x := h.shift
  unfold off
  split_ifs <;> tauto

private def mark (T : Paving (2*3) ι) (i j : Axis) (r : ℕ) (z : ℂ) : ℝ :=
  off r (X T j z) * weight (edge i) z

private theorem mark_zero (T : Paving (2*3) ι) (i j : Axis) (r : ℕ) :
    flux (frame (2*3) 1) (edge i) (mark T i j r) = 0 := by
  have hi : i.val + 1 ≤ 3 := i.isLt
  have h₀ : off r 0 = 0 := by simp [off,OnGrid.zero]
  have h₁ : off r 1 = 0 := by simp [off,OnGrid.one]
  rw [T.flux_sides le_rfl]
  simp only [mark,X,Paving.Coord.vertex _ le_rfl _ hi,Paving.Coord.vertex _ le_rfl _ i.isLt.le,
    Paving.Coord.opposite _ le_rfl _ hi,Paving.Coord.opposite _ le_rfl _ i.isLt.le]
  split_ifs <;> simp [h₀,h₁]

private theorem mark_eq (i j : Axis) (r : ℕ) (t : ι)
    (hu : OnGrid r (delta (edge j) (T.u t))) (hv : OnGrid r (delta (edge j) (T.v t))) :
    flux (T.tile t) (edge i) (mark T i j r) =
      off r (X T j (T.p t)) * flux (T.tile t) (edge i) (weight (edge i)) := by
  rw [Paving.tile,flux_para (T.hu t) (T.hv t) (edge_ne le_rfl i),
    flux_para (T.hu t) (T.hv t) (edge_ne le_rfl i)]
  simp only [mark,X,Paving.Coord.fst,Paving.Coord.snd,Paving.Coord.both,off_shift hv,off_shift hu]
  split <;> ring

theorem on_grid {r : ℕ} (i j : Axis)
    (hu : ∀ s, (i = A.U s ∨ i = A.V s) → j = A.U s → (r:ℝ) * |A.a s| = 1)
    (hv : ∀ s, (i = A.U s ∨ i = A.V s) → j = A.V s → (r:ℝ) * |A.b s| = 1)
    (t : ι) (ht : i = A.U t ∨ i = A.V t) : OnGrid r (X T j (T.p t)) := by
  have h (s : ι) (hs : i = A.U s ∨ i = A.V s) :
      flux (T.tile s) (edge i) (mark T i j r) =
        off r (X T j (T.p s)) * flux (T.tile s) (edge i) (weight (edge i)) ∧
      flux (T.tile s) (edge i) (weight (edge i)) < 0 := by
    refine ⟨mark_eq _ _ _ _ ?_ ?_,flux_weight_parallel _ (T.hu s) (T.hv s) (edge_ne le_rfl i) ?_⟩
    · rw [A.delta_u le_rfl]
      split
      · exact OnGrid.length (hu s hs ‹_›)
      · exact OnGrid.zero r
    · rw [A.delta_v le_rfl]
      split
      · exact OnGrid.length (hv s hs ‹_›)
      · exact OnGrid.zero r
    · rw [A.height_u le_rfl,A.height_v le_rfl]
      exact hs
  by_contra he
  have hneg : flux (frame (2*3) 1) (edge i) (mark T i j r) < 0 := by
    rw [← T.sum_flux (edge_ne le_rfl i)]
    apply Finset.sum_neg'
    · intro s _
      by_cases hs : i = A.U s ∨ i = A.V s
      · rw [(h s hs).1]
        exact mul_nonpos_of_nonneg_of_nonpos (by unfold off; split <;> norm_num) (h s hs).2.le
      · rw [Paving.tile,flux_para (T.hu s) (T.hv s) (edge_ne le_rfl i)]
        simp only [A.height_u le_rfl,A.height_v le_rfl,ite_eq_right hs,le_refl]
    · refine ⟨t,Finset.mem_univ _,?_⟩
      rw [(h t ht).1,off,ite_eq_right he,one_mul]
      exact (h t ht).2
  exact hneg.ne (mark_zero ..)

namespace Grid
variable (H : Grid A p q)
include H

theorem grid_left (h : arrow A i j) (t : ι) (ht : j = A.U t ∨ j = A.V t) :
    OnGrid p (X T i (T.p t)) := by
  refine on_grid j i (fun s _ _ => H.ha s) (fun s hs h' => ?_) t ht
  rcases hs with hs|hs
  · exact (H.asymmetric h ⟨s,hs.symm,h'.symm⟩).elim
  · exact (arrow_ne A h (h'.trans hs.symm)).elim

theorem grid_right (h : arrow A i j) (t : ι) (ht : i = A.U t ∨ i = A.V t) :
    OnGrid q (X T j (T.p t)) := by
  refine on_grid i j (fun s hs h' => ?_) (fun s _ _ => H.hb s) t ht
  rcases hs with hs|hs
  · exact (arrow_ne A h (hs.trans h'.symm)).elim
  · exact (H.asymmetric h ⟨s,h'.symm,hs.symm⟩).elim

theorem grid_u (t : ι) : OnGrid p (X T (A.U t) (T.p t)) :=
  H.grid_left (j := A.V t) ⟨t,rfl,rfl⟩ t (.inr rfl)

theorem grid_v (t : ι) : OnGrid q (X T (A.V t) (T.p t)) :=
  H.grid_right (i := A.U t) ⟨t,rfl,rfl⟩ t (.inl rfl)

end Grid
end Poly.HexArrows
