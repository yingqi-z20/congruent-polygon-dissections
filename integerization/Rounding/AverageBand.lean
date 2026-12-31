module

public import Rounding.Basic

/-! The boundary of a lattice cube and its bounded translates. -/

@[expose] public section
noncomputable section
namespace Rounding

/-- The discrete derivative of a power, with the larger side in the bound.
This version also covers dimension zero. -/
theorem pow_gap_mul {a b : ℕ} (hab : b ≤ a) (d : ℕ) :
    (a^d - b^d) * a ≤ d * (a-b) * a^d := by
  rw [Nat.sub_mul, Nat.sub_le_iff_le_add]
  induction d with
  | zero => simp
  | succ d ih =>
    calc
      a ^ (d+1) * a = a^d * a * b + (a-b) * a^(d+1) := by
        rw [show a^d * a * b = b * a^(d+1) by ring, ← add_mul,
          Nat.add_sub_of_le hab, mul_comm]
      _ ≤ (d * (a-b) * a^d + b^d * a) * b + (a-b) * a^(d+1) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ ih) _
      _ = d * (a-b) * a^d * b + (b^(d+1) * a + (a-b) * a^(d+1)) := by ring
      _ ≤ d * (a-b) * a^d * a + (b^(d+1) * a + (a-b) * a^(d+1)) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ hab) _
      _ = (d+1) * (a-b) * a^(d+1) + b^(d+1) * a := by ring

/-- The number of lattice sites in an annulus of fixed width is bounded
by the volume of the central cube times a constant divided by the radius. -/
theorem box_band_size (r b d : ℕ) :
    ((2*(r+b)+1)^d - (2*(r-b)+1)^d) * r ≤
      d * (4*b) * (2*b+1)^d * (2*r+1)^d := by
  have h : 2*(r-b)+1 ≤ 2*(r+b)+1 := by omega
  have hg : 2*(r+b)+1 - (2*(r-b)+1) ≤ 4*b := by omega
  have hp : 2*(r+b)+1 ≤ (2*b+1)*(2*r+1) := by nlinarith
  rw [mul_assoc (d * (4*b)), ← mul_pow]
  exact le_trans (Nat.mul_le_mul_left _ (show r ≤ 2*(r+b)+1 by omega))
    ((pow_gap_mul h d).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hg)
      (Nat.pow_le_pow_left hp d)))

variable {d : ℕ}

theorem box_band_card (x : Grid d) (r b : ℕ) :
    (box x (r+b) \ box x (r-b)).card * r ≤
      d * (4*b) * (2*b+1)^d * (2*r+1)^d := by
  have sub : box x (r-b) ⊆ box x (r+b) := by
    intro y hy
    exact mem_box.mpr (fun i => (mem_box.mp hy i).trans (by omega))
  rw [Finset.card_sdiff_of_subset sub, card_box, card_box]
  exact box_band_size r b d

/-- A shift by at most b can only change membership here. The inner box
is empty for radii smaller than b, including at its center. -/
def boxBand (x : Grid d) (r b : ℕ) :=
  box x (r+b) \ (if b ≤ r then box x (r-b) else ∅)

theorem boxBand_size (x : Grid d) (r b : ℕ) :
    (boxBand x r b).card * r ≤
      (d * (4*b) + b) * (2*b+1)^d * (2*r+1)^d := by
  unfold boxBand
  split
  · exact (box_band_card x r b).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.le_add_right _ _)))
  · rw [Finset.sdiff_empty,card_box,mul_comm _ r,mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by nlinarith) _)

theorem boxBand_eq_outside {x y u : Grid d} {r b : ℕ}
    (hu : u ∈ box 0 b) (hy : y ∉ boxBand x r b) :
    y + u ∈ box x r ↔ y ∈ box x r := by
  by_cases h : y ∈ box x (r+b)
  · have hh : y ∈ (if b ≤ r then box x (r-b) else ∅) := by
      by_contra e
      exact hy (Finset.mem_sdiff.mpr ⟨h,e⟩)
    split at hh
    · constructor
      · intro _
        exact mem_box.mpr (fun i => (mem_box.mp hh i).trans (by omega))
      · intro _
        refine mem_box.mpr ?_
        intro i
        have ha := mem_box.mp hu i
        have hb := mem_box.mp hh i
        simp only [Pi.zero_apply, sub_zero, abs_le] at ha hb
        rw [Pi.add_apply,abs_le]
        omega
    · exact (Finset.notMem_empty y hh).elim
  · constructor
    · intro he
      apply False.elim
      apply h
      refine mem_box.mpr ?_
      intro i
      have ha := mem_box.mp hu i
      have hb := mem_box.mp he i
      simp only [Pi.zero_apply, sub_zero, Pi.add_apply, abs_le] at ha hb
      rw [abs_le]
      omega
    · intro he
      exact (h (mem_box.mpr (fun i => (mem_box.mp he i).trans (by omega)))).elim

end Rounding
