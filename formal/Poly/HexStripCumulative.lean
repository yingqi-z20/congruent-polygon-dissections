module

public import Poly.HexStripEvenWidth

@[expose] public section

/-! Trace coordinates as signed cumulative lengths of the same three
letters, and the common choice of the marked endpoint. -/

noncomputable section
namespace Poly.HexStrip.Rows
variable {k m : ℕ} (R : Rows 4 k m)

def axisOf (s : Fin k) (j : Dir) : Dir := R.axis s + if R.flip s then -j else j

theorem axisOf_inj (s : Fin k) : Function.Injective (R.axisOf s) := by
  intro i j h
  cases e : R.flip s <;> simpa [axisOf,e] using h

theorem axisOf_leg (s : Fin k) (l : Fin m) :
    R.axisOf s (R.offset l) = R.A.V (s,l) := by
  rw [axisOf,← R.hv,add_sub_cancel]

theorem axisOf_two (s : Fin k) : R.axisOf s 2 = R.axis s + 2 := by
  simp [axisOf,show -(2:Dir) = 2 by decide]

theorem axisOf_pair (s : Fin k) :
    (R.axisOf s 1 = R.axis s + 1 ∧ R.axisOf s 3 = R.axis s - 1) ∨
    (R.axisOf s 1 = R.axis s - 1 ∧ R.axisOf s 3 = R.axis s + 1) := by
  cases e : R.flip s <;> simp [axisOf,e,sub_eq_add_neg,show -(1:Dir) = 3 by decide,
    show -(3:Dir) = 1 by decide]

theorem axisOf_adj (s : Fin k) {c : Dir} (hc : c = 1 ∨ c = 3) : adj (R.axis s) (R.axisOf s c) := by
  rcases R.axisOf_pair s with ⟨h,h'⟩|⟨h,h'⟩ <;> rcases hc with rfl|rfl <;>
    first | rw [h]; exact (show ∀ i : Dir, adj i (i+1) by decide) _
          | rw [h]; exact (show ∀ i : Dir, adj i (i-1) by decide) _
          | rw [h']; exact (show ∀ i : Dir, adj i (i+1) by decide) _
          | rw [h']; exact (show ∀ i : Dir, adj i (i-1) by decide) _

theorem perp_iff (s : Fin k) (l : Fin m) :
    R.A.V (s,l) = R.axis s + 2 ↔ R.offset l = 2 := by
  rw [← R.axisOf_two,← R.axisOf_leg,(R.axisOf_inj s).eq_iff]

def walkSign (s : Fin k) (j : Dir) : ℤ := R.sense s * turnSign (R.axis s) (R.axisOf s j)

theorem walkSign_cases (s : Fin k) (j : Dir) : R.walkSign s j = 1 ∨ R.walkSign s j = -1 := by
  rw [walkSign,turnSign]
  rcases R.sense_cases s with e|e <;> rw [e] <;> split <;> norm_num

variable {R} {D : R.PerpData}

namespace Lattice
variable (B : Lattice D)

def distance (j : Dir) (t : ℕ) : ℤ :=
  ∑ l ∈ Finset.range t, if hl : l < m then
    if R.offset ⟨l,hl⟩ = j then (B.a ⟨l,hl⟩:ℤ) else 0 else 0

theorem dist_zero (j : Dir) : B.distance j 0 = 0 := by simp [distance]

theorem dist_next (j : Dir) (l : Fin m) :
    B.distance j (l.val+1) = B.distance j l.val +
      if R.offset l = j then (B.a l:ℤ) else 0 := by
  rw [distance,distance,Finset.sum_range_succ,dite_eq_left l.isLt]

theorem dist_total (j : Dir) : B.distance j m = B.total j := by
  rw [distance,← Fin.sum_univ_eq_sum_range,total]
  simp

theorem pos (s : Fin k) (t : ℕ) (ht : t ≤ m) (j : Dir) :
    D.pos s t (R.axisOf s j) = D.pos s 0 (R.axisOf s j) +
      R.walkSign s j * B.distance j t := by
  induction t with
  | zero => rw [B.dist_zero,mul_zero,add_zero]
  | succ t ih =>
    let l : Fin m := ⟨t,ht⟩
    rw [B.pos_next s l,B.dist_next j l,move,ih (by omega),← R.axisOf_leg]
    simp only [
      (R.axisOf_inj s).eq_iff]
    by_cases he : R.offset l = j
    · rw [ite_eq_left he.symm,ite_eq_left he,he,walkSign,mul_add,add_assoc]
    · rw [ite_eq_right (Ne.symm he),ite_eq_right he,add_zero,add_zero]

theorem opp_pos (s : Fin k) (t : ℕ) (ht : t ≤ m) :
    D.pos s t (R.axis s+2) = D.pos s 0 (R.axis s+2) + R.walkSign s 2 * B.distance 2 t := by
  simpa only [R.axisOf_two] using B.pos s t ht 2

end Lattice

namespace EvenData
variable (E : EvenData D)

include E in
theorem anchor_exists :
    ∃ t : ℕ, (t = 0 ∨ t = m) ∧ ∀ s, Odd (D.pos s t (R.axis s + 2)) := by
  let u : Fin k := ⟨0,R.hk⟩
  obtain ⟨l,hl⟩ := R.adj_leg u
  have h (s) : adj (R.axis s) (R.A.V (s,l)) := by
    apply (R.leg_case s l).resolve_right
    exact fun he => hl ((R.perp_iff u l).mpr ((R.perp_iff s l).mp he))
  have e (s) := Int.even_iff.mp (E.even_opposite s l (h s)).1
  have p (s) := E.toLattice.opp_pos s l.val l.isLt.le
  by_cases ho : Odd (E.toLattice.distance 2 l.val)
  · refine ⟨0,Or.inl rfl,fun s => ?_⟩
    rw [Int.odd_iff] at ho ⊢
    have he := e s
    rw [p] at he
    rcases R.walkSign_cases s 2 with h|h <;> rw [h] at he <;> omega
  · refine ⟨m,Or.inr rfl,fun s => ?_⟩
    rw [Int.odd_iff] at ho ⊢
    have he := e s
    have ht := Nat.odd_iff.mp E.hL
    rw [p] at he
    rw [E.toLattice.opp_pos s m le_rfl,E.toLattice.dist_total,E.toLattice.perp]
    rcases R.walkSign_cases s 2 with h|h <;> rw [h] at he ⊢ <;> omega

def mark : ℕ := E.anchor_exists.choose

theorem mark_ends : E.mark = 0 ∨ E.mark = m := E.anchor_exists.choose_spec.1

theorem mark_le : E.mark ≤ m := by rcases E.mark_ends with h|h <;> omega

theorem mark_odd (s : Fin k) : Odd (D.pos s E.mark (R.axis s + 2)) :=
  E.anchor_exists.choose_spec.2 s

theorem mark_adj (s : Fin k) {j : Dir} (h : adj (R.axis s) j) :
    Even (D.pos s E.mark j) := by
  rcases E.mark_ends with h'|h' <;> rw [h']
  · exact (E.even_ends s h).1
  · exact (E.even_ends s h).2

theorem mark_even_other (s : Fin k) :
    Even (D.pos s (m-E.mark) (R.axis s + 2)) := by
  have ho := Int.odd_iff.mp (E.mark_odd s)
  have h := Nat.odd_iff.mp E.hL
  have e := E.toLattice.opp_pos s m le_rfl
  rw [E.toLattice.dist_total,E.toLattice.perp] at e
  rcases E.mark_ends with he|he
  · rw [he] at ho
    rw [Int.even_iff,he,Nat.sub_zero]
    rcases R.walkSign_cases s 2 with ht|ht <;> rw [ht] at e <;> omega
  · rw [he] at ho
    rw [Int.even_iff,he,Nat.sub_self]
    rcases R.walkSign_cases s 2 with ht|ht <;> rw [ht] at e <;> omega

end EvenData
end Poly.HexStrip.Rows
