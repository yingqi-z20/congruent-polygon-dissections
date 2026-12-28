module
public import Hepta.FullPencil

@[expose] public section
noncomputable section
namespace Hepta.IndexBound
open Complex Jet
open scoped ComplexConjugate

variable {n d : ℕ}

theorem next_factor (hn : 0 < n) (hu : n.totient ≤ 36) (hd : d ∣ n) (hp : 21 ∣ d)
    (hl : 12 ≤ d.totient) (he : n ≠ d) :
    (2*d ∣ n ∧ (¬2 ∣ d ∨ d.totient ≤ 18)) ∨ (3*d ∣ n ∧ d.totient ≤ 12) := by
  obtain ⟨t,ht⟩ := hd
  obtain ⟨p,hp',hpt⟩ := Nat.exists_prime_and_dvd (show t ≠ 1 by
    intro hw
    rw [hw,mul_one] at ht
    exact he ht)
  have hd : p*d ∣ n := by rw [ht,mul_comm p]; exact Nat.mul_dvd_mul_left _ hpt
  have h := (Nat.le_of_dvd (Nat.totient_pos.mpr hn) (Nat.totient_dvd_of_dvd hd)).trans hu
  have h₂ := hp'.two_le
  by_cases h' : p ∣ d
  · rw [Nat.totient_mul_of_dvd h'] at h
    have h₃ : p≤3 := by nlinarith
    interval_cases p
    · exact .inl ⟨hd,.inr (by omega)⟩
    exact .inr ⟨hd,by omega⟩
  rw [Nat.totient_mul_of_prime_of_not_dvd hp' h'] at h
  have h₃ : p≤4 := by have := (Nat.mul_le_mul_left (p-1) hl).trans h; omega
  interval_cases p
  · exact .inl ⟨hd,.inl h'⟩
  · exact (h' ((by decide : 3 ∣ 21).trans hp)).elim
  exact (by decide : ¬ Nat.Prime 4) hp' |>.elim

theorem up_to_36 (hn : 0 < n) (hu : n.totient ≤ 36) (hd : 21 ∣ n) (hl : 63 ≤ n) :
    n=63 ∨ n=84 ∨ n=126 := by
  have aux {d} (hh : d ∣ n) (hw : d=84 ∨ d=126) : n=d := by
    by_contra h
    have hm := next_factor hn hu hh (by rcases hw with rfl|rfl <;> decide)
      (by rcases hw with rfl|rfl <;> decide) h
    rcases hm with ⟨_,e⟩|⟨_,e⟩ <;> rcases hw with rfl|rfl <;> revert e <;> decide
  rcases next_factor hn hu hd dvd_rfl (by decide) (by omega) with ⟨he,_⟩|⟨he,_⟩
  · rcases next_factor hn hu he (by decide) (by decide) (by omega) with ⟨d,_⟩|⟨d,_⟩
    · exact .inr (.inl (aux d (.inl rfl)))
    exact .inr (.inr (aux d (.inr rfl)))
  by_cases h : n=63
  · exact .inl h
  rcases next_factor hn hu he (by decide) (by decide) h with ⟨d,_⟩|⟨_,e⟩
  · exact .inr (.inr (aux d (.inr rfl)))
  exact ((by decide : ¬Nat.totient 63 ≤ 12) e).elim

end Hepta.IndexBound

