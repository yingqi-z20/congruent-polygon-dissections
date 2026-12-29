module
public import Hepta.FineRows

@[expose] public section
namespace Hepta.Fine
open Petal

abbrev Entry := ℕ × ℕ

def packColumn (p : Entry → Bool) : List Entry → ℕ
  | [] => 0
  | r::l => 2*packColumn p l+(p r).toNat

theorem column_bit (p : Entry → Bool) {r : Entry} {l : List Entry} {i : ℕ}
    (h : l[i]?=some r) : (packColumn p l).testBit i=p r := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero =>
      simp at h
      subst a
      rw [packColumn,Nat.testBit_zero]
      cases p r <;> simp [Nat.add_mod]
    | succ i =>
      rw [List.getElem?_cons_succ] at h
      rw [packColumn,Nat.testBit_succ]
      have he : (2*packColumn p l+(p a).toNat)/2=packColumn p l :=
        by cases p a <;> simp; omega
      rw [he,ih h]

def full (n : ℕ) := packColumn (fun _ => true) (options n)

def column (n : ℕ) (b : Bool) (j : ℕ) :=
  packColumn (fun r => (if b then r.2 else r.1).testBit j) (options n)

structure Bits where
  all : ℕ
  col : Bool → ℕ → ℕ

def Valid (n : ℕ) (b : Bits) : Prop :=
  b.all=full n ∧ (∀ j<2*n, b.col false j=column n false j) ∧
      (∀ j<n, b.col true j=column n true j)

def keep (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,a => a
  | k+1,v,a => if v=0 then a else
      let j := v.log2
      keep f k (v &&& (2^j-1)) (a &&& f j)

theorem keep_bit {f : ℕ → ℕ} {i a v : ℕ} (k : ℕ) (ha : a.testBit i)
    (hf : ∀ j, v.testBit j → (f j).testBit i) : (keep f k v a).testBit i := by
  induction k generalizing a v with
  | zero => exact ha
  | succ k ih =>
    rw [keep]
    split
    · exact ha
    rename_i hn
    apply ih
    · rw [Nat.testBit_and,ha,hf _ (Nat.testBit_log2 hn)];rfl
    intro j h
    rw [Nat.testBit_and,Bool.and_eq_true] at h
    exact hf j h.1

def select (b : Bits) (kind : Bool) (k : ℕ) (v : Mask) (a : ℕ) :=
  keep (fun i => b.all ^^^ b.col kind i) k v.no (keep (b.col kind) k v.yes a)

theorem selected {m : Mask} {b : Bits} {kind : Bool} {v i k a : ℕ} {g : ℕ → Bool}
    (ha : a.testBit i) (hb : b.all.testBit i)
    (hv : m.Fits v g) (hg : ∀ j<v, (b.col kind j).testBit i=g j) :
    (select b kind k m a).testBit i := by
  apply keep_bit
  · apply keep_bit _ ha
    intro j hj
    obtain ⟨hz,he⟩ := (hv j).1 hj
    rw [hg j hz,he]
  intro j hj
  obtain ⟨hz,he⟩ := (hv j).2 hj
  rw [Nat.testBit_xor,hb,hg j hz,he];rfl

end Hepta.Fine
