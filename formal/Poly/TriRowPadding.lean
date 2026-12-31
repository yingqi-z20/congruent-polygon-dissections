module

public import Poly.TriRowBasic
public import Poly.TriCover

@[expose] public section

/-! Horizontal bars fill every nonnegative gap divisible by the piece size.
The endpoint profiles can therefore be compared either literally or modulo q. -/

namespace Poly.TriWords.Row
open TriBoard Set

variable {m n k : ℕ} {a b c : Profile}

def row (y l r : ℤ) : Set Point := {p | p.2 = y ∧ l ≤ p.1 ∧ p.1 < r}

theorem one_bar (m : ℕ) (y l : ℤ) : Tiled m (row y l (l + (2*m+1:ℕ))) := by
  let p : Piece := ⟨(l+m,y),fun _ => 0⟩
  have e : row y l (l + (2*m+1:ℕ)) = range (p.loc (m := m)) := by
    ext ⟨x,t⟩
    simp only [row,mem_ofPred_eq,mem_range]
    constructor
    · rintro ⟨rfl,hl,hr⟩
      rcases lt_trichotomy x (l+m) with h | h | h
      · refine ⟨some (true,⟨(l+m-x-1).toNat,by omega⟩),?_⟩
        simp [p,Piece.loc,Piece.d,dir,vec,Prod.ext_iff]
        omega
      · exact ⟨none,by simp [p,Piece.loc,h]⟩
      · refine ⟨some (false,⟨(x-(l+m)-1).toNat,by omega⟩),?_⟩
        simp [p,Piece.loc,Piece.d,dir,vec,Prod.ext_iff]
        omega
    · rintro ⟨_ | ⟨_ | _, i⟩, h⟩ <;>
        simp [p,Piece.loc,Piece.d,dir,vec,Prod.ext_iff] at h <;> omega
  rw [e]
  exact .piece m _

theorem many_bars (m k : ℕ) (y l : ℤ) : Tiled m (row y l (l + amount m k)) := by
  induction k with
  | zero =>
    have e : row y l (l + amount m 0) = ∅ := by
      ext p
      simp [row]
    rw [e]
    exact .empty m
  | succ k ih =>
    have h := amount_large m k
    have e : row y l (l + amount m (k+1)) =
        row y l (l + amount m k) ∪ row y (l + amount m k) (l + amount m k + (2*m+1:ℕ)) := by
      rw [amount_add,show amount m 1 = ((2*m+1:ℕ):ℤ) by simp [amount]]
      ext p
      simp only [row,mem_ofPred_eq,mem_union]
      omega
    rw [e]
    exact ih.union (one_bar m y _) (disjoint_left.mpr fun _ hu hv => hu.2.2.not_ge hv.2.1)

theorem Patch.of_dvd (le : ∀ i < n, a i ≤ b i)
    (hd : ∀ i < n, ((2*m+1:ℕ) : ℤ) ∣ b i - a i) : Patch m n a b := by
  let B (i : Fin n) := row i.val (a i.val) (b i.val)
  have e : cells n a b = ⋃ i, B i := by
    ext ⟨x,y⟩
    simp only [cells,mem_ofPred_eq,mem_iUnion,B,row]
    constructor
    · rintro ⟨hy,hy',hl,hr⟩
      exact ⟨⟨y.toNat,by omega⟩,by dsimp; omega,hl,hr⟩
    · rintro ⟨i,rfl,hl,hr⟩
      exact ⟨by omega,by omega,by simpa using hl,by simpa using hr⟩
  refine ⟨le,?_⟩
  rw [e]
  apply Tiled.iUnion
  · intro i
    have he := Int.toNat_of_nonneg (sub_nonneg.mpr (le i i.isLt))
    have hd' := hd i i.isLt
    rw [← he,Int.natCast_dvd_natCast] at hd'
    obtain ⟨k,hk⟩ := hd'
    have he' : b i = a i + amount m k := by
      rw [amount,mul_comm k,← hk,he,add_sub_cancel]
    unfold B
    rw [he']
    exact many_bars _ _ _ _
  · intro i j hij
    exact disjoint_left.mpr fun _ hi hj =>
      hij (Fin.ext (Int.ofNat_inj.mp (hi.1.symm.trans hj.1)))

theorem Patch.trans (h : Patch m n a b) (g : Patch m n b c) : Patch m n a c := by
  have e : cells n a c = cells n a b ∪ cells n b c := by
    ext p
    simp only [cells,mem_ofPred_eq,mem_union]
    by_cases hi : p.2.toNat < n
    · have hl := h.le _ hi
      have hr := g.le _ hi
      omega
    · omega
  refine ⟨fun i hi => (h.le _ hi).trans (g.le _ hi),?_⟩
  rw [e]
  exact h.tiled.union g.tiled (disjoint_left.mpr fun _ hu hv => hu.2.2.2.not_ge hv.2.2.1)

private theorem bound (a b : Profile) (n : ℕ) : ∃ k : ℕ, ∀ i < n, a i ≤ b i + k := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨max k (a n - b n).toNat,fun i hi => ?_⟩
    by_cases h : i = n
    · subst i
      omega
    · have := hk i (by omega)
      omega

theorem Move.of_dvd (hd : ∀ i < n, ((2*m+1:ℕ) : ℤ) ∣ b i - a i) : Move m n a b := by
  obtain ⟨k,hk⟩ := bound a b n
  refine ⟨k,Patch.of_dvd (fun i hi => (hk i hi).trans (add_le_add_right (amount_large m k) _)) ?_⟩
  intro i hi
  rw [bump,add_sub_right_comm]
  exact dvd_add (hd _ hi) (amount_dvd _ _)

theorem Patch.extend (h : Patch m n a (bump (amount m k) b)) (l : ℕ) :
    Patch m n a (bump (amount m (k+l)) b) := by
  apply h.trans
  apply Patch.of_dvd
  · intro i _
    rw [bump,bump,amount_add]
    have := amount_large m l
    omega
  · intro i _
    rw [bump,bump,amount_add,← add_assoc,add_sub_cancel_left]
    exact amount_dvd _ _

end Poly.TriWords.Row
