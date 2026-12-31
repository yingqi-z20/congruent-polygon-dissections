module

public import Poly.SignedDilation

@[expose] public section

/-! Two halves obtained from different diagonals can be compared
without dividing by two in an additive quotient. Cut both along their
common triangular part, then use the half turn on the remaining pieces. -/

noncomputable section
namespace Poly.Signed
open Hepta Complex Winding

variable {Γ : AddSubgroup ℂ} {R : AddSubgroup Fn} {x y : ℂ} {n : ℕ}

/-- The midpoint x/2 serves only as a cut vertex. The sole translation
used below is x itself. The proof works for either orientation. -/
theorem diagonal (hm : moves Γ n ≤ R) (hn : 0 < n) (he : Even n)
    (hx : x ∈ Γ) (y : ℂ) : A R 0 (x-y) y = A R 0 (x-y) x := by
  have h₁ := split_edge R 0 (b := x-y) (c := y) (d := x/2) (by simp [det]; ring)
  have h₂ := split_edge R (x-y) (b := x) (c := 0) (d := x/2) (by simp [det]; ring)
  rw [A_rotate R 0 (x-y) x,A_rotate R (x/2) (x-y) x,A_rotate R 0 (x-y) (x/2)] at h₂
  have h₃ : A R 0 (x/2) y = A R (x/2) (x-y) x := by
    rw [A_rotate R x (x/2) (x-y)]
    simpa only [sub_zero,show x-x/2 = x/2 by ring] using (A_half hm hn he hx 0 (x/2) y).symm
  rw [h₁,h₂,h₃,add_comm]

theorem twice_vertex (hm : moves Γ n ≤ R) (hn : 0 < n) (he : Even n)
    (hx : x ∈ Γ) (hy : y ∈ Γ) : A R 0 x ((2:ℕ) • y) = B R x y := by
  have hs := split_edge R x (b := (2:ℕ) • y) (c := 0) (d := y) (by simp [det,two_smul]; ring)
  rw [A_rotate R 0 x _,A_rotate R y x _,A_rotate R 0 x y] at hs
  have ht := A_translate (moves_trans hm) hy 0 (x-y) y
  rw [zero_add,sub_add_cancel,← two_smul ℕ y] at ht
  have hb := B_sub_left (moves_trans hm) hx hy hy
  rw [B_self,sub_zero] at hb
  rw [hs,ht,diagonal hm hn he hx,← hb,B_tri,sub_add_cancel]

theorem dilate_two_half (hm : moves Γ n ≤ R) (hn : 0 < n) (he : Even n)
    (hx : x ∈ Γ) (hy : (2:ℕ) • y ∈ Γ) :
    dilate R x y 2 = B R x ((2:ℕ) • y) := by
  rw [dilate,A_swap R 0 ((2:ℕ) • y) _,twice_vertex hm hn he hy hx,
    B_swap R x ((2:ℕ) • y),neg_neg]

/-- The recurrence only needs the doubled second vector to be in the lattice. -/
theorem dilate_succ_two (hm : moves Γ n ≤ R) (hn : 0 < n) (he : Even n)
    (hx : x ∈ Γ) (hy : (2:ℕ) • y ∈ Γ) (j : ℕ) :
    dilate R x y (j+2) = dilate R x y j + (j+1) • B R x ((2:ℕ) • y) := by
  rw [dilate_add (moves_trans hm) x y j 2 (Γ.nsmul_mem hx _) hy,
    dilate_two_half hm hn he hx hy,B_nsmul_left (moves_trans hm) hx hy,succ_nsmul (B R x ((2:ℕ) • y)) j]
  abel

theorem dilate_square_half (hm : moves Γ n ≤ R) (hn : 0 < n) (he : Even n)
    (hx : x ∈ Γ) (hy : (2:ℕ) • y ∈ Γ)
    (hB : B R x ((2:ℕ) • y) = (4:ℕ) • A R 0 x y) (j : ℕ) :
    dilate R x y j = j^2 • A R 0 x y := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j with _|_|j
    · simp
    · simp
    · rw [dilate_succ_two hm hn he hx hy j,ih j (by omega),hB,← mul_nsmul,← add_nsmul]
      rw [show j^2+4*(j+1)=(j+2)^2 by ring]

end Poly.Signed
