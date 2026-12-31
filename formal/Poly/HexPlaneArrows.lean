module

public import Poly.HexStripSquare

@[expose] public section

/-!
# Orientation of congruent projected rectangles

All lengths are measured in units of the outer side. Write p and q for
the reciprocals of the U- and V-lengths. If p and q are coprime, a line
in a projection can meet only rectangles of one orientation. Applying
this twice shows that a whole projection has a single orientation.
-/

noncomputable section
namespace Poly.HexArrows
open HexStrip Hepta Set

abbrev Axis := Fin 3
variable {ι : Type*} {T : Paving (2*3) ι} {p q : ℕ} {i j : Axis}

structure Grid (A : T.Axes) (p q : ℕ) : Prop where
  hp : 0 < p
  hq : 0 < q
  cop : Nat.Coprime p q
  ha : ∀ t, (p : ℝ) * |A.a t| = 1
  hb : ∀ t, (q : ℝ) * |A.b t| = 1

variable [Fintype ι] (A : T.Axes)

def hit (i : Axis) (x : ℝ) (t : ι) : Prop := x ∈ Ico (A.lo le_rfl i t) (A.hi le_rfl i t)

def arrow (i j : Axis) : Prop := ∃ t, A.U t = i ∧ A.V t = j

omit [Fintype ι] in
theorem arrow_ne (h : arrow A i j) : i ≠ j := by
  obtain ⟨t,rfl,rfl⟩ := h
  exact A.distinct t

open Classical in
def count (a : ι → Prop) : ℕ := ∑ t, if a t then 1 else 0

theorem count_pos {a : ι → Prop} : 0 < count a ↔ ∃ t, a t := by
  classical
  rw [count,← Finset.card_filter,Finset.card_pos]
  simp [Finset.Nonempty]

open Classical in
theorem count_cast (a : ι → Prop) [DecidablePred a] : (count a : ℝ) = ∑ t, if a t then 1 else 0 := by
  rw [count,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : a t <;> simp [h]

def line (i j : Axis) (x : ℝ) :=
  count (fun t => ((A.U t = i ∧ A.V t = j) ∧ hit A i x t))

def reverseLine (i j : Axis) (x : ℝ) :=
  count (fun t => ((A.U t = j ∧ A.V t = i) ∧ hit A i x t))

variable {A}

private theorem rect_of_arrow (t : ι) (hi : A.U t = i) (hj : A.V t = j) (F G : ℝ → ℝ) :
    A.rect le_rfl i j F G t =
      (F (A.hi le_rfl i t) - F (A.lo le_rfl i t)) *
      (G (A.hi le_rfl j t) - G (A.lo le_rfl j t)) :=
  A.rect_pair le_rfl i j F G ⟨t,Or.inl ⟨hi.symm,hj.symm⟩⟩

private theorem rect_of_reverse (t : ι) (hi : A.U t = j) (hj : A.V t = i) (F G : ℝ → ℝ) :
    A.rect le_rfl i j F G t =
      (F (A.hi le_rfl i t) - F (A.lo le_rfl i t)) *
      (G (A.hi le_rfl j t) - G (A.lo le_rfl j t)) :=
  A.rect_pair le_rfl i j F G ⟨t,Or.inr ⟨hj.symm,hi.symm⟩⟩

theorem rect_zero (t : ι) (h : ¬ (A.U t = i ∧ A.V t = j))
    (h' : ¬ (A.U t = j ∧ A.V t = i)) (F G : ℝ → ℝ) : A.rect le_rfl i j F G t = 0 := by
  rw [Paving.Axes.rect,ite_eq_right (fun he => h ⟨he.1.symm,he.2.symm⟩),
    ite_eq_right (fun he => h' ⟨he.2.symm,he.1.symm⟩),zero_add]

namespace Grid
variable (H : Grid A p q)
include H

open Classical in
theorem line_sum (hij : i ≠ j) (x : ℝ) :
    p * line A i j x + q * reverseLine A i j x = if x ∈ Ico (0:ℝ) 1 then p*q else 0 := by
  have eq (t : ι) :
      (p:ℝ) * (if ((A.U t = i ∧ A.V t = j) ∧ hit A i x t) then 1 else 0) +
      (q:ℝ) * (if ((A.U t = j ∧ A.V t = i) ∧ hit A i x t) then 1 else 0) =
      ((p:ℝ)*q) * A.rect le_rfl i j (cut x) id t := by
    by_cases h : A.U t = i ∧ A.V t = j
    · have h' : A.U t ≠ j := h.1 ▸ hij
      rw [rect_of_arrow _ h.1 h.2,cut_diff (A.strict ..),id_eq,id_eq,A.size,
        Paving.Axes.amount,ite_eq_right (Ne.symm h')]
      simp only [h.1,h.2,hij,hit,true_and,false_and,↓reduceIte,mul_zero,add_zero]
      linear_combination -((p:ℝ) * (if x ∈ Ico (A.lo le_rfl i t) (A.hi le_rfl i t)
        then 1 else 0)) * H.hb t
    by_cases h' : A.U t = j ∧ A.V t = i
    · rw [rect_of_reverse _ h'.1 h'.2,cut_diff (A.strict ..),id_eq,id_eq,A.size,
        Paving.Axes.amount,ite_eq_left h'.1.symm]
      simp only [h'.1,h'.2,hij.symm,hit,true_and,false_and,↓reduceIte,mul_zero,zero_add]
      linear_combination -((q:ℝ) * (if x ∈ Ico (A.lo le_rfl i t) (A.hi le_rfl i t)
        then 1 else 0)) * H.ha t
    · simp only [h,h',false_and,↓reduceIte,rect_zero _ h h',mul_zero,zero_add]
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,line,reverseLine,count_cast,count_cast,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (fun t _ => eq t)]
  rw [← Finset.mul_sum,A.sum_rect le_rfl,ite_eq_right hij,cut_diff one_pos]
  split <;> simp

theorem line_full (hij : i ≠ j) {x : ℝ} (h : 0 < line A i j x) :
    x ∈ Ico (0:ℝ) 1 ∧ line A i j x = q ∧ reverseLine A i j x = 0 := by
  have he := H.line_sum hij x
  have h1 := Nat.mul_pos H.hp h
  split at he
  · rename_i hx
    have hd := H.cop.symm.dvd_of_dvd_mul_left
      ((Nat.dvd_add_iff_left (dvd_mul_right q (reverseLine A i j x))).mpr
        (he ▸ dvd_mul_left q p))
    have hq := Nat.mul_le_mul_left p (Nat.le_of_dvd h hd)
    exact ⟨hx,Nat.eq_of_mul_eq_mul_left H.hp (by omega),Nat.eq_of_mul_eq_mul_left H.hq
      (by rw [mul_zero]; omega)⟩
  · omega

omit H in
theorem crosses (A : T.Axes) (hij : i ≠ j) {x y : ℝ}
    (hx : x ∈ Ico (0:ℝ) 1) (hy : y ∈ Ico (0:ℝ) 1) :
    ∃ t, ((A.U t = i ∧ A.V t = j) ∨ (A.U t = j ∧ A.V t = i)) ∧ hit A i x t ∧ hit A j y t := by
  have he := A.sum_rect le_rfl i j (cut x) (cut y)
  rw [ite_eq_right hij,cut_diff one_pos,cut_diff one_pos,ite_eq_left hx,ite_eq_left hy,
    one_mul] at he
  obtain ⟨t,_,ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero (he.trans_ne one_ne_zero)
  have h : (A.U t = i ∧ A.V t = j) ∨ (A.U t = j ∧ A.V t = i) :=
    by_contra fun hn => ht (rect_zero _ (not_or.mp hn).1 (not_or.mp hn).2 _ _)
  refine ⟨t,h,?_⟩
  rcases h with h|h
  · rw [rect_of_arrow _ h.1 h.2,cut_diff (A.strict ..),cut_diff (A.strict ..)] at ht
    split_ifs at ht <;> simp_all only [hit,zero_mul,mul_zero,ne_eq,not_true_eq_false,and_self]
  · rw [rect_of_reverse _ h.1 h.2,cut_diff (A.strict ..),cut_diff (A.strict ..)] at ht
    split_ifs at ht <;> simp_all only [hit,zero_mul,mul_zero,ne_eq,not_true_eq_false,and_self]

omit H in
theorem complete (A : T.Axes) (hij : i ≠ j) : arrow A i j ∨ arrow A j i := by
  have h : (0:ℝ) ∈ Ico 0 1 := ⟨le_rfl,zero_lt_one⟩
  obtain ⟨t,h',_⟩ := crosses A hij h h
  exact h'.elim (fun ht => Or.inl ⟨t,ht⟩) (fun ht => Or.inr ⟨t,ht⟩)

theorem asymmetric (h : arrow A i j) : ¬ arrow A j i := by
  have hij := arrow_ne A h
  obtain ⟨t,ht⟩ := h
  rintro ⟨s,hs⟩
  let x := A.lo le_rfl i t
  let y := A.lo le_rfl j s
  have h1 : 0 < line A i j x := count_pos.mpr ⟨t,ht,le_rfl,A.strict ..⟩
  have h2 : 0 < line A j i y := count_pos.mpr ⟨s,hs,le_rfl,A.strict ..⟩
  obtain ⟨hx,_,h₁⟩ := H.line_full hij h1
  obtain ⟨hy,_,h₂⟩ := H.line_full hij.symm h2
  obtain ⟨r,h|h,hr,hr'⟩ := crosses A hij hx hy
  · exact (Nat.ne_of_gt (show 0 < reverseLine A j i y from count_pos.mpr ⟨r,h,hr'⟩)) h₂
  · exact (Nat.ne_of_gt (show 0 < reverseLine A i j x from count_pos.mpr ⟨r,h,hr⟩)) h₁

end Grid
end Poly.HexArrows
