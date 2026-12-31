import Mathlib.Data.Nat.Basic

/- Arithmetic of the revised endpoints. Each of the four geometric
   constructions is an explicit hypothesis of the last theorem. -/
namespace IntervalAudit

def first (n : ℕ) : ℕ :=
  if n < 42500 then 33*n else if n < 1360000 then n+42500 else n+32768

def last (n : ℕ) : ℕ :=
  if n < 98304 then n+n^2/700 else if n < 2^28 then 2*n+n^3/32 else 2*n+n^3/3

def Short (n k : ℕ) : Prop :=
  ∃ a b : ℕ, (a = n ∨ b = n) ∧ k = a+b ∧ 42500 ≤ a ∧ a ≤ b ∧ b ≤ 32*a

def Long (n k : ℕ) : Prop :=
  ∃ a b : ℕ, (a = n ∨ b = n) ∧ k = a+b ∧ 32768 ≤ a ∧ 32*a ≤ b ∧
    b ≤ a^2 ∧ 700*b ≤ n^2

def High (n k : ℕ) : Prop :=
  98304 ≤ n ∧ 22*n ≤ k ∧
    (32*(k-2*n) ≤ n^3 ∨ (2^28 ≤ n ∧ 3*(k-2*n) ≤ n^3))

def Large (n k : ℕ) : Prop :=
  2^30 ≤ n ∧ n+32768 ≤ k ∧ k ≤ 2*n+n^3/3

theorem low {n k : ℕ} (hn : 32768 ≤ n) (ht : n ≤ 2^30)
    (hl : first n ≤ k) (hu : 700*(k-n) ≤ n^2) : Short n k ∨ Long n k := by
  have hd : 700*n ≤ n^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_right n (by omega)
  unfold first at hl
  have hf : 32768 ≤ k-n := by split at hl <;> [skip; split at hl] <;> omega
  by_cases h : n ≤ k-n
  · by_cases h' : k-n < 32*n
    · have hs : 42500 ≤ n := by split at hl <;> omega
      exact Or.inl ⟨n, k-n, Or.inl rfl, by omega, hs, h, by omega⟩
    · exact Or.inr ⟨n, k-n, Or.inl rfl, by omega, hn, by omega, by omega, hu⟩
  · by_cases h' : n < 32*(k-n)
    · have hs : 42500 ≤ k-n := by split at hl <;> [skip; split at hl] <;> omega
      exact Or.inl ⟨k-n, n, Or.inr rfl, by omega, hs, by omega, by omega⟩
    · have hs : 32768*32768 ≤ (k-n)^2 := by
        rw [Nat.pow_two]
        exact Nat.mul_le_mul hf hf
      exact Or.inr ⟨k-n, n, Or.inr rfl, by omega, hf, by omega, by omega, hd⟩

theorem route {n k : ℕ} (hn : 32768 ≤ n) (hl : first n ≤ k) (hu : k ≤ last n) :
    Short n k ∨ Long n k ∨ High n k ∨ Large n k := by
  unfold last at hu
  by_cases h : 2^30 ≤ n
  · right; right; right
    unfold first at hl
    simp only [ite_eq_right (show ¬ n < 42500 by omega), ite_eq_right (show ¬ n < 1360000 by omega)] at hl
    simp only [ite_eq_right (show ¬ n < 98304 by omega), ite_eq_right (show ¬ n < 2^28 by omega)] at hu
    exact ⟨h, hl, hu⟩
  by_cases h' : 98304 ≤ n ∧ 22*n ≤ k
  · right; right; left
    refine ⟨h'.1, h'.2, ?_⟩
    split at hu
    · omega
    split at hu
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, by omega⟩
  have small : 700*(k-n) ≤ n^2 := by
    split at hu
    · omega
    have : 98304*n ≤ n^2 := by
      rw [Nat.pow_two]
      exact Nat.mul_le_mul_right n (by omega)
    omega
  exact Or.imp_right Or.inl (low hn (by omega) hl small)

theorem assemble (can : ℕ → ℕ → Prop)
    (short : ∀ n k, Short n k → can n k)
    (long : ∀ n k, Long n k → can n k)
    (high : ∀ n k, High n k → can n k)
    (large : ∀ n k, Large n k → can n k)
    {n k : ℕ} (hn : 32768 ≤ n) (hl : first n ≤ k) (hu : k ≤ last n) : can n k := by
  rcases route hn hl hu with x | x | x | x
  · exact short n k x
  · exact long n k x
  · exact high n k x
  · exact large n k x

#print axioms route
#print axioms assemble
end IntervalAudit
