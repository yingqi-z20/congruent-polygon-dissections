module
public import Hepta.TriPeriod

@[expose] public section
noncomputable section
namespace Hepta.IndexBound
open Complex Jet
open scoped ComplexConjugate

variable {n d : ℕ}

variable {r j : ℕ}

theorem residue (hd : d=3 ∨ d=6) (ht : ∀ k : ℕ, d ∣ j*k ↔ d ∣ k) :
    j%d=1 ∨ j%d=d-1 := by
  rcases hd with rfl|rfl
  · have hn : ¬ 3 ∣ j*1 := mt (ht 1).mp (by decide)
    omega
  have hn : ¬ 6 ∣ j*2 := mt (ht 2).mp (by decide)
  have hm : ¬ 6 ∣ j*3 := mt (ht 3).mp (by decide)
  have he : j%6=0 ∨ j%6=1 ∨ j%6=2 ∨ j%6=3 ∨ j%6=4 ∨ j%6=5 := by omega
  rcases he with e|e|e|e|e|e
  · exact (hn ⟨2*(j/6),by omega⟩).elim
  · exact .inl e
  · exact (hm ⟨3*(j/6)+1,by omega⟩).elim
  · exact (hn ⟨2*(j/6)+1,by omega⟩).elim
  · exact (hm ⟨3*(j/6)+2,by omega⟩).elim
  exact .inr e

theorem two_residues (hn : 0 < n) (hd : d=3 ∨ d=6) (he : n=r*d)
    (h : atOrder n j=d) : j%n=r ∨ j%n=n-r := by
  have h₀ : 0 < d := by omega
  have h₁ : 0 < r := Nat.pos_of_dvd_of_pos (by rw [he];exact dvd_mul_right _ _) hn
  have h₂ : r ∣ j :=
    (Nat.mul_dvd_mul_iff_right h₀).mp (by rw [← he];exact (at_dvd hn).mp (dvd_of_eq h))
  obtain ⟨t,rfl⟩ := h₂
  have ht (k) : d ∣ t*k ↔ d ∣ k := by
    rw [← Nat.mul_dvd_mul_iff_left h₁,← Nat.mul_assoc,← he,← at_dvd hn,h]
  rw [he,Nat.mul_mod_mul_left]
  rcases residue hd ht with e|e
  · left;rw [e,mul_one]
  right;rw [e,Nat.mul_sub,mul_one]

end Hepta.IndexBound

