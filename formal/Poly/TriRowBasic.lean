module

public import Poly.TriWords

@[expose] public section

/-!
# Row profiles on the integer board

A patch fills each interval [u i, v i) in a prescribed range of rows.
A move allows the right profile to be shifted by the *same* nonnegative
multiple of q on every row. This stronger invariant lets successive moves
be joined by a single horizontal translation.
-/

namespace Poly.TriWords.Row
open Set TriBoard

abbrev Profile := ℕ → ℤ

def entry (w : Word) (i : ℕ) : ℤ := w[i]?.getD 0

def cells (n : ℕ) (u v : Profile) : Set Point :=
  {p | 0 ≤ p.2 ∧ p.2 < (n:ℤ) ∧ u p.2.toNat ≤ p.1 ∧ p.1 < v p.2.toNat}

structure Patch (m n : ℕ) (u v : Profile) : Prop where
  le : ∀ i < n, u i ≤ v i
  tiled : Tiled m (cells n u v)

def amount (m k : ℕ) : ℤ := ↑(k*(2*m+1))

def bump (a : ℤ) (v : Profile) : Profile := fun i => v i + a

def Move (m n : ℕ) (u v : Profile) : Prop :=
  ∃ k, Patch m n u (bump (amount m k) v)

structure Realizes (m : ℕ) (u v : Word) : Prop where
  len : u.length = v.length
  move : Move m u.length (entry u) (entry v)

variable {m n i : ℕ} {a b c d : Profile} {u v : Word}

@[simp] theorem amount_zero (m : ℕ) : amount m 0 = 0 := by simp [amount]

theorem amount_add (m k l : ℕ) : amount m (k+l) = amount m k + amount m l := by
  simp only [amount,add_mul,Nat.cast_add]

theorem amount_large (m k : ℕ) : (k:ℤ) ≤ amount m k := by
  unfold amount
  exact_mod_cast (Nat.le_mul_of_pos_right k (by omega : 0 < 2*m+1))

theorem amount_dvd (m k : ℕ) : ((2*m+1:ℕ):ℤ) ∣ amount m k := by
  exact Int.natCast_dvd_natCast.mpr (dvd_mul_left _ _)

theorem Patch.move (h : Patch m n a b) : Move m n a b :=
  ⟨0, by rw [amount_zero,show bump 0 b = b by ext; exact add_zero _]; exact h⟩

theorem Patch.congr (h : Patch m n a b) (hl : ∀ i < n, a i = c i) (hr : ∀ i < n, b i = d i) :
    Patch m n c d := by
  refine ⟨fun i hi => by rw [← hl i hi,← hr i hi]; exact h.le i hi,?_⟩
  have e : cells n a b = cells n c d := by
    ext p
    simp only [cells,mem_ofPred_eq]
    by_cases hy : 0 ≤ p.2 ∧ p.2 < (n:ℤ)
    · have hi : p.2.toNat < n := by omega
      rw [hl _ hi,hr _ hi]
    · tauto
  rw [← e]
  exact h.tiled

theorem Move.congr (h : Move m n a b) (hl : ∀ i < n, a i = c i) (hr : ∀ i < n, b i = d i) :
    Move m n c d := by
  obtain ⟨k,h⟩ := h
  exact ⟨k,h.congr hl (fun i hi => by rw [bump,bump,hr i hi])⟩

theorem entry_run (j : ℤ) (hi : i < n) : entry (run j n) i = j := by
  simp only [entry,run,List.getElem?_eq_getElem (by simpa : i < (List.replicate n j).length),
    List.getElem_replicate,Option.getD_some]

theorem entry_desc (j : ℤ) (hi : i < n) : entry (desc j n) i = j-i := by
  simp only [entry,desc,List.getElem?_map,List.getElem?_range hi,Option.map_some,Option.getD_some]

theorem entry_mirror (hi : i < u.length) : entry (mirror u) i = -entry u i - i := by
  simp [entry,mirror,List.getElem?_eq_getElem hi]

theorem entry_residue (hi : i < u.length) :
    entry (residue m u) i = entry u i % ((2*m+1:ℕ) : ℤ) := by
  simp [entry,residue,List.getElem?_eq_getElem hi]

theorem entry_left (hi : i < u.length) : entry (u ++ v) i = entry u i := by
  rw [entry,List.getElem?_append_left hi,entry]

theorem entry_right (hi : u.length ≤ i) : entry (u ++ v) i = entry v (i-u.length) := by
  rw [entry,List.getElem?_append_right hi,entry]

@[simp] theorem entry_zero (j : ℤ) (w : Word) : entry (j :: w) 0 = j := rfl
@[simp] theorem entry_succ (j : ℤ) (w : Word) (i : ℕ) :
    entry (j :: w) (i+1) = entry w i := by rw [entry,List.getElem?_cons_succ,entry]

end Poly.TriWords.Row
