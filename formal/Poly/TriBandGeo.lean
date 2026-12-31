module

public import Poly.TriBoard

@[expose] public section

/-! The trapezoids and the two triangular boards.
In barycentric coordinates the three sectors are marked by the unique
cyclic transition from a large to a small coordinate. -/

namespace Poly.TriBoard.Band
open Set

def column (H : ℕ) : Set Point := {p | p.1 = 0 ∧ 0 ≤ p.2 ∧ p.2 < (H:ℤ)}

def post (m : ℕ) : Piece := ⟨(0,m), fun _ => 1⟩

theorem column_piece (m : ℕ) :
    column (2*m+1) = range ((post m).loc (m := m)) := by
  ext ⟨x,y⟩
  simp only [column, mem_ofPred_eq, mem_range]
  constructor
  · rintro ⟨rfl,hy,hy'⟩
    rcases lt_trichotomy y m with h | h | h
    · refine ⟨some (false, ⟨((m:ℤ)-y-1).toNat, by omega⟩), ?_⟩
      simp [post, Piece.loc, Piece.d, dir, vec, Prod.smul_mk]
      omega
    · exact ⟨none, by simp [Piece.loc, post, h]⟩
    · refine ⟨some (true, ⟨(y-(m:ℤ)-1).toNat, by omega⟩), ?_⟩
      simp [post, Piece.loc, Piece.d, dir, vec, Prod.smul_mk]
      omega
  · rintro ⟨_ | ⟨_ | _, i⟩, h⟩ <;>
      simp [post, Piece.loc, Piece.d, dir, vec, Prod.smul_mk] at h <;> omega

theorem mem_move (v p : Point) (S : Set Point) :
    p ∈ (fun q => v+q) '' S ↔ p-v ∈ S := by
  constructor
  · rintro ⟨q,hq,rfl⟩
    simpa using hq
  · intro h
    exact ⟨_,h,add_sub_cancel _ _⟩

theorem column_add (H K : ℕ) :
    column (H+K) = column H ∪ (fun p => ((0,H) : Point)+p) '' column K ∧
    Disjoint (column H) ((fun p => ((0,H) : Point)+p) '' column K) := by
  constructor
  · ext p
    simp only [mem_union, mem_move, column, mem_ofPred_eq, Prod.fst_sub, Prod.snd_sub]
    omega
  · rw [Set.disjoint_left]
    intro p
    simp only [mem_move, column, mem_ofPred_eq, Prod.fst_sub, Prod.snd_sub]
    omega

theorem grow (H b : ℕ) :
    band H (b+1) = column H ∪ (fun p => ((1,0) : Point)+p) '' band H b ∧
    Disjoint (column H) ((fun p => ((1,0) : Point)+p) '' band H b) := by
  constructor
  · ext p
    simp only [mem_union, mem_move, column, band, mem_ofPred_eq, Prod.fst_sub, Prod.snd_sub]
    omega
  · rw [Set.disjoint_left]
    intro p
    simp only [mem_move, column, band, mem_ofPred_eq, Prod.fst_sub, Prod.snd_sub]
    omega

theorem stack (H K b : ℕ) :
    band (H+K) b = band H (b+K) ∪ (fun p => ((0,H) : Point)+p) '' band K b ∧
    Disjoint (band H (b+K)) ((fun p => ((0,H) : Point)+p) '' band K b) := by
  constructor
  · ext p
    simp only [mem_union, mem_move, band, mem_ofPred_eq, Prod.fst_sub, Prod.snd_sub]
    omega
  · rw [Set.disjoint_left]
    intro p
    simp only [mem_move, band, mem_ofPred_eq, Prod.fst_sub, Prod.snd_sub]
    omega

/-- Cyclic shift of the three barycentric coordinates. -/
def spin (c : ℤ) (p : Point) : Point := (p.2,c-p.1-p.2)

theorem spin_inj (c : ℤ) : Function.Injective (spin c) := by
  rintro ⟨x,y⟩ ⟨x',y'⟩ h
  simp only [spin, Prod.mk.injEq] at *
  omega

theorem spin_step (c : ℤ) (p : Point) (b : Bool) (d : Fin 3) (j : ℕ) :
    spin c (p + j • dir b d) = spin c p + j • dir b (d+1) := by
  cases b <;> fin_cases d <;>
    simp [spin, dir, vec, Prod.smul_mk, show (1+1 : Fin 3) = 2 by decide,
      show (2+1 : Fin 3) = 0 by decide] <;> omega

theorem mem_spin (c : ℤ) (p : Point) (S : Set Point) :
    p ∈ spin c '' S ↔ (c-p.1-p.2,p.1) ∈ S := by
  constructor
  · rintro ⟨⟨x,y⟩,hq,rfl⟩
    simpa [spin, show c-y-(c-x-y) = x by omega] using hq
  · intro h
    exact ⟨_,h, by simp [spin, show c-(c-p.1-p.2)-p.1 = p.2 by omega]⟩

def sector (L : ℕ) (c : ℤ) : Set Point :=
  {p | L ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 < L ∧ p.1+p.2 ≤ c}

def sideSum (L : ℕ) (e : Bool) : ℤ := if e then 3*(L:ℤ)-2 else 3*(L:ℤ)-1

def width (L : ℕ) (e : Bool) : ℕ := if e then L-1 else L

theorem sector_eq {L : ℕ} (hL : 0 < L) (e : Bool) :
    sector L (sideSum L e) = (fun p => ((L,0) : Point)+p) '' band L (width L e) := by
  ext p
  cases e <;>
    simp only [mem_move, sector, sideSum, width, band, mem_ofPred_eq, Prod.fst_sub,
      Prod.snd_sub, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem sector_partition (L : ℕ) (e : Bool) :
    let c := sideSum L e
    let S := sector L c
    let T := spin c '' S
    let U := spin c '' T
    board (3*L) e = S ∪ T ∪ U ∧ Disjoint S T ∧ Disjoint (S ∪ T) U := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · ext p
    cases e <;>
      simp only [board, mem_union, mem_spin, sector, sideSum, mem_ofPred_eq,
        Bool.false_eq_true, ↓reduceIte] <;> omega
  · rw [Set.disjoint_left]
    intro p
    simp only [mem_spin, sector, mem_ofPred_eq]
    omega
  · rw [Set.disjoint_left]
    intro p
    simp only [mem_union, mem_spin, sector, mem_ofPred_eq]
    omega

end Poly.TriBoard.Band
