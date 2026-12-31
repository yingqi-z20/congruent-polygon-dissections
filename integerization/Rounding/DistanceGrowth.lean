module

public import Rounding.Basic

@[expose] public section

/-! Counting growth in blocks. After t blocks, more than half the core
is reached. A further t blocks leave no unreached core vertex. -/
namespace Rounding

theorem count_growth {N H t : ℕ} (hH : 0 < H) (ht : N < 2^t)
    (r : ℕ → ℕ) (hr : Monotone r) (hu : ∀ i, r i ≤ N) (hp : 0 < r 0)
    (hs : ∀ i, min (r i) (N-r i) ≤ H * (r (i+1) - r i)) :
    r (H*t + H*t) = N := by
  have telescoping (i j : ℕ) :
      j * min (r i) (N-r (i+j)) ≤ H * (r (i+j) - r i) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h₁ := hr (show i ≤ i+j by omega)
      have h₂ := hr (show i+j ≤ i+(j+1) by omega)
      have e : r (i+(j+1)) - r i = (r (i+j) - r i) + (r (i+j+1) - r (i+j)) := by
        rw [Nat.add_comm (_ - _), Nat.add_assoc i j 1, Nat.sub_add_sub_cancel h₂ h₁]
      rw [Nat.succ_mul,e,Nat.mul_add]
      exact Nat.add_le_add ((Nat.mul_le_mul_left j (by omega)).trans ih)
        (le_trans (by omega) (hs (i+j)))
  have block (i : ℕ) : min (r i) (N-r (i+H)) ≤ r (i+H) - r i :=
    Nat.le_of_mul_le_mul_left (telescoping i H) hH
  have early (j : ℕ) : r (H*j) ≤ N-r (H*j) → 2^j ≤ r (H*j) := by
    induction j with
    | zero => simpa using (fun _ : r 0 ≤ N-r 0 => show 1 ≤ r 0 from hp)
    | succ j ih =>
      rw [Nat.mul_succ,pow_succ]
      intro he
      have hm := hr (show H*j ≤ H*j+H by omega)
      have hd := block (H*j)
      have h := ih (by omega)
      omega
  have hhalf : N-r (H*t) < r (H*t) := by
    by_contra! h
    exact (not_le.mpr ht) ((early t h).trans (hu _))
  have late (j : ℕ) : 2^j * (N-r (H*t+H*j)) ≤ N-r (H*t) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,pow_succ,Nat.mul_assoc]
      refine (Nat.mul_le_mul_left (2^j) ?_).trans ih
      have hm := hr (show H*t ≤ H*t+H*j by omega)
      have hd := block (H*t+H*j)
      have h := hu (H*t+H*j+H)
      omega
  by_contra hn
  have hp' : 1 ≤ N-r (H*t+H*t) := by have := hu (H*t+H*t); omega
  have h := (Nat.mul_le_mul_left (2^t) hp').trans (late t)
  omega

end Rounding
