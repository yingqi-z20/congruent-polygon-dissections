module
public import Mathlib.Data.Nat.Bitwise

@[expose] public section
namespace Hepta.Petal


/-- The positive and negative halves of a rotational orbit are stored in
consecutive bits. -/
def idx (n : ℕ) (b : Bool) (k : ℕ) := if b then n+k else k

def count (n : ℕ) (q : ℕ → Bool) (r b : Bool) (k : ℕ) : ℕ :=
  (q (idx n b ((k+1)%n))).toNat + (q (idx n b ((k+n-1)%n))).toNat +
  (q (idx n (b ^^ r) k)).toNat

structure State where
  q : ℕ → Bool
  a : ℕ → Bool
  b : ℕ → Bool
  p : ℕ → Bool

def Law (n : ℕ) (s : State) := ∃ r : Bool, ∀ k < n, ∀ t,
  count n s.q r t k + (s.a k).toNat + (s.b k).toNat = (s.p k).toNat

def pack (q : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => if q n then 2^n + pack q n else pack q n

theorem pack_lt (q : ℕ → Bool) (n : ℕ) : pack q n < 2^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,Nat.pow_succ]
    split <;> omega

theorem pack_get (q : ℕ → Bool) (n i : ℕ) (hi : i<n) : (pack q n).testBit i = q i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pack]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h
    · have he := Nat.testBit_eq_false_of_lt (pack_lt q i)
      cases h : q i <;> simp [he,Nat.testBit_two_pow_add_eq]
    · split
      · rw [Nat.testBit_two_pow_add_gt h,ih h]
      · exact ih h

theorem get_count {n : ℕ} (q : ℕ → Bool) (r b : Bool) (k : ℕ) (hk : k < n) :
    count n (pack q (2*n)).testBit r b k = count n q r b k := by
  have ht (j : ℕ) (a : Bool) (h : j<n) : idx n a j < 2*n := by unfold idx; split <;> omega
  have hn : 0<n := by omega
  rw [count,count, pack_get _ _ _ (ht _ _ (Nat.mod_lt _ hn)),
    pack_get _ _ _ (ht _ _ (Nat.mod_lt _ hn)),pack_get _ _ _ (ht _ _ hk)]

def fits (n q : ℕ) (r : Bool) : Bool :=
  (List.range n).all fun k =>
    let x := count n q.testBit r false k
    x ≤ 1 && (x == count n q.testBit r true k)

def tableCheck (n q : ℕ) (table : List (ℕ × ℕ)) : Bool :=
  [false,true].all fun r => !(fits n q r) || table.any fun p =>
    p.1 == q && (List.range n).all (fun k =>
      ((p.2.testBit k).toNat == count n q.testBit r false k))

def Complete (n : ℕ) (table : List (ℕ × ℕ)) :=
  ∀ q < 2^(2*n), tableCheck n q table

theorem Law.entry {n : ℕ} {s : State} {table : List (ℕ × ℕ)} (h : Law n s)
    (ht : Complete n table) :
    ∃ v ∈ table, (∀ k < 2*n, v.1.testBit k = s.q k) ∧
      ∀ k < n, (v.2.testBit k).toNat + (s.a k).toNat + (s.b k).toNat = (s.p k).toNat := by
  obtain ⟨r,h⟩ := h
  have hf : fits n (pack s.q (2*n)) r := by
    rw [fits,List.all_eq_true]
    intro k hk
    have hk := List.mem_range.mp hk
    simp only [get_count _ _ _ _ hk,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    have h₁ := h k hk false
    have h₂ := h k hk true
    have hmax : (s.p k).toNat ≤ 1 := by cases s.p k <;> decide
    omega
  have hh := List.all_eq_true.mp (ht _ (pack_lt s.q (2*n))) r (by cases r <;> simp)
  rw [hf,Bool.not_true,Bool.false_or,List.any_eq_true] at hh
  obtain ⟨v,hv,hv'⟩ := hh
  simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at hv'
  refine ⟨v,hv,fun k hk => ?_, fun k hk => ?_⟩
  · rw [hv'.1,pack_get _ _ _ hk]
  · rw [hv'.2 k (List.mem_range.mpr hk),get_count _ _ _ _ hk,h k hk false]

end Hepta.Petal
