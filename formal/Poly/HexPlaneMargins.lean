module

public import Poly.HexPlaneMissing

@[expose] public section

/-! Counting projected rectangles and their two outermost rows.
When there is a single row, its two boundary contacts count separately. -/

noncomputable section
namespace Poly.HexArrows
open HexStrip Set

variable {ι : Type*} [Fintype ι] {T : Paving (2*3) ι} {A : T.Axes}
variable {i j : Axis} {p q : ℕ}

open Classical in
def mark (x : ℝ) : ℕ := if OnGrid 1 x then 1 else 0

def score (A : T.Axes) (t : ι) : ℕ :=
  mark (X T (A.U t) (T.p t)) + mark (X T (A.U t) (T.p t) + A.a t)

private def test (x : ℝ) : ℝ := if x = 0 then 0 else if x = 1 then 2 else 1

private theorem test_difference {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) (h : x < y) :
    test y - test x = ((mark x + mark y : ℕ) : ℝ) := by
  have hx' := h.trans_le hy
  have hy' := hx.trans_lt h
  simp only [mark,OnGrid.unit_interval hx hx'.le,OnGrid.unit_interval hy'.le hy,
    hx'.ne,hy'.ne',or_false,false_or,test,↓reduceIte]
  split_ifs <;> norm_num

private theorem test_tile (A : T.Axes) (t : ι) :
    test (A.hi le_rfl (A.U t) t) - test (A.lo le_rfl (A.U t) t) = (score A t : ℝ) := by
  let S := A.square le_rfl (A.distinct t)
  let l : A.Pair (A.U t) (A.V t) := ⟨t,.inl ⟨rfl,rfl⟩⟩
  have hl := S.horizontal l
  have hr := S.vertical l
  have sub := (subset_iUnion
    (fun k => Icc (S.a k) (S.b k) ×ˢ Icc (S.c k) (S.d k)) l).trans S.cover.subset
  have hx : 0 ≤ S.a l := (sub (show (S.a l,S.c l) ∈ _ from
    ⟨left_mem_Icc.mpr hl.le,left_mem_Icc.mpr hr.le⟩)).1.1
  have hy : S.b l ≤ 1 := (sub (show (S.b l,S.c l) ∈ _ from
    ⟨right_mem_Icc.mpr hl.le,left_mem_Icc.mpr hr.le⟩)).1.2
  refine (test_difference hx hy hl).trans ?_
  change ((mark (A.lo le_rfl (A.U t) t) + mark (A.hi le_rfl (A.U t) t) : ℕ) : ℝ) = _
  simp only [Paving.Axes.lo,Paving.Axes.hi,Paving.Axes.amount,↓reduceIte,score,X]
  rcases le_total ((T.coord le_rfl (A.U t)).F (T.p t))
      ((T.coord le_rfl (A.U t)).F (T.p t) + A.a t) with h|h
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right h,max_eq_left h,add_comm]

namespace Grid
variable (H : Grid A p q)
include H

theorem uniform (hij : i ≠ j) :
    count (fun t => (A.U t = i ∧ A.V t = j) ∨ (A.U t = j ∧ A.V t = i)) = p*q := by
  have eq (t : ι) :
      (if (A.U t = i ∧ A.V t = j) ∨ (A.U t = j ∧ A.V t = i) then (1:ℝ) else 0) =
      ((p:ℝ)*q) * A.rect le_rfl i j id id t := by
    split
    · rename_i h
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        simp only [Paving.Axes.rect,inc_id,A.distinct t,(A.distinct t).symm,true_and,
          false_and,↓reduceIte,zero_add,add_zero]
      · rw [mul_mul_mul_comm,H.ha,H.hb,one_mul]
      · rw [mul_comm |A.b t|,mul_mul_mul_comm,H.ha,H.hb,one_mul]
    · rename_i h
      rw [rect_zero _ (not_or.mp h).1 (not_or.mp h).2,mul_zero]
  apply Nat.cast_injective (R := ℝ)
  rw [count_cast,Finset.sum_congr rfl (fun t _ => eq t),← Finset.mul_sum,
    A.sum_rect le_rfl,ite_eq_right hij]
  simp

theorem margins (h : arrow A i j) :
    (∑ t, if A.U t = i ∧ A.V t = j then score A t else 0) = 2*q := by
  have hij := arrow_ne A h
  have eq (t : ι) :
      ((if A.U t = i ∧ A.V t = j then score A t else 0 : ℕ) : ℝ) =
      (q:ℝ) * A.rect le_rfl i j test id t := by
    split
    · rename_i he
      obtain ⟨rfl,rfl⟩ := he
      rw [A.rect_pair le_rfl (A.U t) (A.V t) test id ⟨t,.inl ⟨rfl,rfl⟩⟩,
        test_tile,id_eq,id_eq,A.size,Paving.Axes.amount,ite_eq_right (A.distinct t).symm,
        mul_left_comm,H.hb,mul_one]
    · rename_i ht
      have h' : ¬ (A.U t = j ∧ A.V t = i) := fun ht' => H.asymmetric h ⟨t,ht'⟩
      rw [rect_zero _ ht h',mul_zero,Nat.cast_zero]
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_sum,Finset.sum_congr rfl (fun t _ => eq t),← Finset.mul_sum,
    A.sum_rect le_rfl,ite_eq_right hij]
  norm_num [test]
  ring

end Grid
end Poly.HexArrows
