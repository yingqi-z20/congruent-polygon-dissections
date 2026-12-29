module
public import Hepta.PetalFlow

@[expose] public section
namespace Hepta.Fine
open Petal

/-- A double row truncated after k columns. -/
def chunk (n q k : ℕ) := q &&& ((2^k-1) ||| ((2^k-1) <<< n))

def extend (n k a : ℕ) : List ℕ :=
  [a,a ||| 2^k,a ||| 2^(n+k),a ||| 2^k ||| 2^(n+k)]

variable {n q k : ℕ}

theorem pref (n q k i : ℕ) :
    (chunk n q k).testBit i = true ↔
    q.testBit i = true ∧ (i<k ∨ n≤i ∧ i<n+k) := by
  simp only [chunk,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft,
    Nat.testBit_two_pow_sub_one,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  grind

theorem chunk_full (hq : q<2^(2*n)) : chunk n q n=q := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Bool.eq_iff_iff,pref]
  by_cases hi : i<2*n
  · grind
  have hf : q<2^i := Nat.lt_of_lt_of_le hq (Nat.pow_le_pow_right (by decide : 0<2) (by omega))
  simp [Nat.testBit_eq_false_of_lt hf]

theorem extend_mem (n q k : ℕ) :
    chunk n q (k+1) ∈ extend n k (chunk n q k) := by
  have hh : chunk n q (k+1) = chunk n q k |||
      (if q.testBit k then 2^k else 0) ||| (if q.testBit (n+k) then 2^(n+k) else 0) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Bool.eq_iff_iff,pref]
    simp only [Nat.testBit_or,Bool.or_eq_true,pref]
    split <;> split <;> simp only [Nat.testBit_two_pow,decide_eq_true_eq,Nat.zero_testBit] <;> grind
  rw [hh]
  split <;> split <;> simp [extend]

theorem chunk_bit (n q k j : ℕ) (h : j<k) (b : Bool) :
    (chunk n q k).testBit (idx n b j) = q.testBit (idx n b j) := by
  rw [Bool.eq_iff_iff,pref]
  cases b <;> simp [idx,h]

theorem chunk_count (hk : k<n) (hl : 2≤k) (q : ℕ) (r b : Bool) :
    count n (chunk n q (k+1)).testBit r b (k-1) = count n q.testBit r b (k-1) := by
  have he : (k-1+n-1)%n=k-2 := by
    rw [show k-1+n-1=n+(k-2) by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
  rw [count,count,he,show k-1+1=k by omega,Nat.mod_eq_of_lt hk,
    chunk_bit _ _ _ _ (by omega),chunk_bit _ _ _ _ (by omega),
    chunk_bit _ _ _ _ (by omega)]

end Hepta.Fine
