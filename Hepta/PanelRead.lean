module
public import Hepta.EncodePanel

@[expose] public section
namespace Hepta.Pack
open Complex Q42 Jet
open scoped ComplexConjugate


variable {L : Layout 7} {z : ℂ} {w : Run}
section
variable (z : ℂ) (x : Fin 6 → ℂ)

@[simp] theorem read_zero : readV z x 0 = 0 := rfl
@[simp] theorem read_pair (a b : Term) :
    readV z x (pair a b) = duo (a.ev z x) (b.ev z x) := by funext i; cases i <;> rfl
@[simp] theorem read_add (u v : V) :
    readV z x (u+v) = readV z x u + readV z x v := by funext i; exact Term.ev_add .. 
@[simp] theorem read_neg (v : V) : readV z x (-v) = -readV z x v := by funext i; exact Term.ev_neg ..
@[simp] theorem read_mult (s : Term) (v : V) :
    readV z x (mult s v) = s.ev z x • readV z x v := by funext i; exact Term.ev_mul ..
end

namespace Read
variable (h : Pose L z w)
include h

theorem act (j p q) (v : V) :
    readV z (shifts L) (applyP w j p q v) = (h.diag.panel j p q).act (readV z (shifts L) v) := by
  rw [applyP,read_pair]
  simp only [Term.ev_add,Term.ev_mul,projection h]
  rfl

theorem R (j) : readV z (shifts L) (right w j) = (h.diag.base j).R := by
  rw [right,read_pair,Term.ev_neg,projection h,projection h]
  rfl

theorem left_eq (j) (v : V) :
    (left w j v).ev z (shifts L) = (h.diag.base j).left (readV z (shifts L) v) := by
  rw [left,Panel.left_apply,Term.ev_sub,Term.ev_mul,Term.ev_mul,projection h,projection h]
  rfl

theorem adj_eq (j) (v : V) :
    readV z (shifts L) (adj w j v) = (h.diag.base j).adj.act (readV z (shifts L) v) := by
  rw [adj,read_pair,left_eq h,Panel.left_apply,Term.ev_add,Term.ev_mul,Term.ev_mul,
    Term.ev_neg,projection h,projection h]
  funext b
  cases b
  · rw [duo_false,Panel.act_false,Panel.adj,neg_mul,sub_eq_add_neg]
  · rw [duo_true,Panel.act_true,Panel.adj,map_neg,conj_conj]
    rfl

theorem det_eq (j) (x : Fin 6 → ℂ) : (det w j).ev z x = (h.diag.base j).det := by
  simp only [det,Term.ev_sub,Term.ev_mul,block h]
  rfl

end Read

/-- Inverse denominator at every residue. At a singular block this is the
B pivot, elsewhere the determinant. -/
structure Rates where
  row : Run
  data : List NumK

namespace Rates

def rate (r : Rates) (j : ℕ) := r.data.getD (j%42) NumK.zero

def unitEq (r : Rates) (j : ℕ) : Term :=
  (.num (r.rate j):Term) * (if mainFreq r.row.side j then amp r.row j 0 0 true false
    else det r.row j) - 1

def ready (r : Rates) : Bool :=
  (List.range 42).all fun j => (r.unitEq j).direct

def inv (r : Rates) (j : ℕ) (v : V) : V :=
  if mainFreq r.row.side j then 0 else mult (.num (r.rate j)) (adj r.row j v)

def solve (r : Rates) (j : ℕ) (v : V) : V :=
  if mainFreq r.row.side j then pair 0 (v false * .num (r.rate j)) else r.inv j v

end Rates

structure Readable (r : Rates) (h : Pose L z r.row) : Prop where
  run : r.row ∈ runs
  extra : r.row.extra = false
  ready : r.ready

namespace Readable
variable {r : Rates} {h : Pose L z r.row} (a : Readable r h)
include a

theorem rate (j) :
    (r.rate j).val z * (if mainFreq r.row.side j then (h.diag.base j).b else (h.diag.base j).det) = 1 := by
  have ht : (r.unitEq (j%42)).direct := List.all_eq_true.mp a.ready _ (List.mem_range.mpr
    (Nat.mod_lt _ (by decide)))
  have he := Term.direct_ok h.prim ht
  have hh : mainFreq r.row.side (j%42) = mainFreq r.row.side j := by
    simp [mainFreq,Nat.mod_mod_of_dvd _ (show 3 ∣ 42 by decide),
      Nat.mod_mod_of_dvd _ (show 2 ∣ 42 by decide)]
  rw [Rates.unitEq,Term.ev_sub,Term.ev_mul,Term.ev_num,Term.ev_one,sub_eq_zero,hh,
    show r.rate (j%42) = r.rate j by simp [Rates.rate]] at he
  rw [← h.base_period j]
  split at he <;> rename_i hj
  · rw [Read.block h] at he
    rw [ite_eq_left hj]
    exact he
  · rw [Read.det_eq h] at he
    rw [ite_eq_right hj]
    exact he

theorem inv (j) (v : V) :
    readV z (shifts L) (r.inv j v) = (h.diag.base j).inv (readV z (shifts L) v) := by
  unfold Rates.inv
  split
  · rename_i he
    rw [read_zero,Panel.inv,h.singular a.run he,inv_zero,zero_smul,LinearMap.zero_apply]
  · rename_i he
    have ht := a.rate j
    simp only [he] at ht
    rw [read_mult,Term.ev_num,Read.adj_eq h,eq_inv_of_mul_eq_one_left ht]
    rfl

theorem solve (j) (v : V) :
    readV z (shifts L) (r.solve j v) = (h.diag.base j).solve (readV z (shifts L) v) := by
  unfold Rates.solve
  split
  · rename_i he
    have ht := a.rate j
    simp only [he,↓reduceIte] at ht
    rw [Panel.solve,h.singular a.run he,ite_eq_left rfl,read_pair,Term.ev_zero,
      Term.ev_mul,Term.ev_num,eq_inv_of_mul_eq_one_left ht,div_eq_mul_inv]
    rfl
  · rename_i he
    rw [Panel.solve,ite_eq_right (h.regular a.run a.extra (Bool.eq_false_iff.mpr he))]
    exact a.inv _ _

end Readable
end Hepta.Pack

