module

public import Poly.DirectSixCertPack

@[expose] public section

/-! Each product adds the eight bilinear coefficient tables over
the cubic divisors of a fixed quartic monomial. -/
namespace Poly.DirectSix.Series.Certificate
open Finset

abbrev Words := Fin 20 → Fin 8 → ℕ

def column (a : Mask) (W : Words) (k : Fin 35) (l : Fin 4) : ℕ :=
  ∑ r : Fin 20, ∑ i : Fin 4, if advance r i = k then
    ∑ j : Fin 8, widen (W r j) * (coeff a j i l).val else 0

def component (a : Mask) (W : Words) (k : Fin 35) (l : Fin 4) (h : Fin 16) : ℕ :=
  ∑ r : Fin 20, ∑ i : Fin 4, if advance r i = k then
    ∑ j : Fin 8, byte (W r j) h * (coeff a j i l).val else 0

variable (a : Mask) (W : Words) (k : Fin 35) (l : Fin 4)

private theorem component_lt (h : Fin 16) : component a W k l h < radix := by
  have hh (r : Fin 20) (i : Fin 4) (j : Fin 8) :
      byte (W r j) h * (coeff a j i l).val ≤ 255 * 180 :=
    Nat.mul_le_mul (byte_lt _ _) (Nat.le_of_lt_succ (ZMod.val_lt _))
  have he : component a W k l h ≤ ∑ _r : Fin 20, ∑ _i : Fin 4, ∑ _j : Fin 8, 255*180 := by
    apply Finset.sum_le_sum
    intro r _
    apply Finset.sum_le_sum
    intro i _
    split
    · exact Finset.sum_le_sum (fun j _ => hh r i j)
    · exact Nat.zero_le _
  exact he.trans_lt (by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; decide)

private theorem group_words : column a W k l = pack (component a W k l) := by
  rw [column,pack]
  simp only [component,sum_mul]
  rw [sum_comm (s := univ (α := Fin 16))]
  apply sum_congr rfl
  intro r _
  rw [sum_comm (s := univ (α := Fin 16))]
  apply sum_congr rfl
  intro i _
  by_cases he : advance r i = k
  · simp only [he,ite_true,widen,pack,sum_mul]
    rw [sum_comm (s := univ (α := Fin 16))]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro h _
    ring
  · simp [he]

def weight (W : Words) (h : Fin 16) (r : Fin 20) (j : Fin 8) : K :=
  byte (W r j) h

theorem column_eq (h : Fin 16) :
    (lane (column a W k l) h.val : K) =
      ∑ r : Fin 20, ∑ i : Fin 4, if advance r i = k then
        ∑ j : Fin 8, weight W h r j * coeff a j i l else 0 := by
  rw [group_words,lane_pack _ (component_lt a W k l)]
  simp only [component,Nat.cast_sum,Nat.cast_ite,Nat.cast_mul,ZMod.natCast_zmod_val,
    Nat.cast_zero,weight]

def expected (k : Fin 35) (l i b : Fin 4) : ℕ := if pureFourth i = k ∧ b = l then 1 else 0

def Good (a : Mask) (W : Words) : Prop :=
  ∀ k : Fin 35, ∀ l i b : Fin 4,
    lane (column a W k l) (slot i b).val % 181 = expected k l i b

instance : Decidable (Good a W) := by unfold Good; infer_instance

theorem certified (hw : Good a W) (u v : Fin 4) :
    (∑ r : Fin 20, ∑ i : Fin 4, if advance r i = k then
        ∑ j : Fin 8, weight W (slot u v) r j * coeff a j i l else 0) =
      if pureFourth u = k ∧ v = l then (1 : K) else 0 := by
  rw [← column_eq,← ZMod.natCast_mod,hw]
  simp [expected]

end Poly.DirectSix.Series.Certificate
