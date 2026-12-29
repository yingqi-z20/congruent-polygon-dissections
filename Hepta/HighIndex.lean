module
public import Hepta.NoLarge84

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}


theorem q_eight (hh : 6 < F.h) : 8 ≤ F.q := by
  by_contra! hn
  have h₁ : F.m.totient ≤ 36 := by
    have ht : 12 ∣ F.m.totient := Nat.totient_dvd_of_dvd F.dvd21
    have := F.arithmetic
    omega
  have h₂ : F.m=63 ∨ F.m=126 := by
    have := F.large_not84 hh
    rcases IndexBound.up_to_36 F.mpos h₁ F.dvd21 F.large with h|h|h <;> omega
  have h₃ := F.low_plain h₂
  have h₄ := F.lit_lower.trans (card_union_le ..)
  have h₅ := card_union_le (F.lit F.r) (F.lit (F.h-F.r))
  have h₆ (s) : (F.lit s).card ≤ F.q := by
    apply le_trans _ (F.tile_card s)
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(F.lit_iff.mp hi).1⟩
  have hg : F.m.totient=6*groups F.m := groups_eq F.L.seven_dvd_order
  have he : F.m.totient=36 := by rcases h₂ with h|h <;> rw [h] <;> decide
  have := h₆ F.r
  have := h₆ (F.h-F.r)
  omega

theorem nonresonance (hh : 9 < F.h) : ¬F.q ∣ 14 := by
  intro hv
  have hq := F.q_eight (by omega)
  have he : F.q=14 := by
    obtain ⟨i,hi⟩ := hv
    have : i≤1 := by nlinarith
    interval_cases i
    · simp at hi
    · simpa using hi.symm
  have ht : F.m.totient ≤ 36 := by
    by_cases hh' : 7 ∣ F.h
    · have hd := (by decide : Nat.Coprime 3 7).mul_dvd_of_dvd_of_dvd F.three_h hh'
      have hf : 84 ∣ F.m.totient := by
        have hs : 294 ∣ F.m := by rw [F.mul,he];exact Nat.mul_dvd_mul hd (dvd_refl 14)
        exact Nat.totient_dvd_of_dvd hs
      have := F.arithmetic
      have := Nat.totient_pos.mpr F.mpos
      omega
    have : 12 ∣ F.m.totient := Nat.totient_dvd_of_dvd F.dvd21
    have := F.sharp hh'
    omega
  have hm := F.mul
  rw [he] at hm
  rcases IndexBound.up_to_36 F.mpos ht F.dvd21 F.large with h|h|h <;> omega

end Hepta.Mirror.Frame

