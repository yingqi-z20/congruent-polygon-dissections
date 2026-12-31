module

public import Poly.OctRankProfileStep

@[expose] public section

/-! Interpolate the 32 free coefficients in order of degree, breaking ties
lexicographically. Each selected word sees its associated bit and possibly
some earlier bits, so extension by one coordinate leaves all earlier
equations unchanged. The empty word fixes the affine constant. -/

namespace Poly.HexStrip.Rows.Oct.ProfileProof

def pivot : ℕ → Word
  | 1 => [1,1,2]
  | 2 => [1,1,3]
  | 3 => [1,2,2]
  | 4 => [1,2,3]
  | 5 => [1,3,2]
  | 6 => [1,3,3]
  | 7 => [2,2,3]
  | 8 => [2,3,3]
  | 9 => [1,1,1,1]
  | 10 => [1,1,1,2]
  | 11 => [1,1,1,3]
  | 12 => [1,1,2,2]
  | 13 => [1,1,2,3]
  | 14 => [1,1,3,2]
  | 15 => [1,1,3,3]
  | 16 => [1,2,1,2]
  | 17 => [1,2,1,3]
  | 18 => [1,2,2,2]
  | 19 => [1,2,2,3]
  | 20 => [1,2,3,2]
  | 21 => [1,2,3,3]
  | 22 => [1,3,1,3]
  | 23 => [1,3,2,2]
  | 24 => [1,3,2,3]
  | 25 => [1,3,3,2]
  | 26 => [1,3,3,3]
  | 27 => [2,2,2,2]
  | 28 => [2,2,2,3]
  | 29 => [2,2,3,3]
  | 30 => [2,3,2,3]
  | 31 => [2,3,3,3]
  | 32 => [3,3,3,3]
  | _ => []

private theorem triangular : ∀ a b, ∀ j : Fin 33,
    let m := normal a b (pivot j.val)
    m < 2^(j.val + 1) ∧ m ^^^ 2^j.val < 2^j.val := by
  decide +kernel

private theorem lower (θ : ℕ → F) (i m : ℕ) (x : F) (hm : m < 2^i) :
    ev (Function.update θ i x) m = ev θ m := by
  unfold ev
  apply finsum_congr
  intro j
  by_cases hj : j = i
  · subst j
    simp [Nat.testBit_lt_two_pow hm]
  · rw [Function.update_of_ne hj]

private theorem extend (w : Word) (a b : Bool) (n : ℕ) (hn : n ≤ 33) :
    ∃ θ, ∀ i < n, Fits w a b θ (pivot i) := by
  induction n with
  | zero => exact ⟨fun _ => 0, by simp⟩
  | succ n ih =>
    obtain ⟨θ, hθ⟩ := ih (by omega)
    let m := normal a b (pivot n)
    let x := sub w (pivot n) + ev θ (m ^^^ 2^n)
    let θ' := Function.update θ n x
    refine ⟨θ', ?_⟩
    intro i hi
    unfold Fits
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hi'
    · have e := ev_xor θ' (m ^^^ 2^i) (2^i)
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, ev_pow] at e
      have hm : m ^^^ 2^i < 2^i := (triangular a b ⟨i, hn⟩).2
      change _ = ev θ' m
      rw [e, lower _ _ _ _ hm, show θ' i = x from Function.update_self _ _ _]
      unfold x
      rw [add_left_comm, CharTwo.add_self_eq_zero, add_zero]
    · have hm := (triangular a b ⟨i, by omega⟩).1
      rw [lower _ _ _ _ (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hi'))]
      exact hθ i hi'

theorem fit_pivots (w : Word) (a b : Bool) :
    ∃ θ, θ 0 = 1 ∧ ∀ i < 33, Fits w a b θ (pivot i) := by
  obtain ⟨θ, hθ⟩ := extend w a b 33 le_rfl
  refine ⟨θ, ?_, hθ⟩
  have h := hθ 0 (by decide)
  have hn : normal a b [] = 1 := by cases a <;> cases b <;> rfl
  change sub w [] = ev θ (normal a b []) at h
  rw [sub_nil, hn, ev_one] at h
  exact h.symm

end Poly.HexStrip.Rows.Oct.ProfileProof
