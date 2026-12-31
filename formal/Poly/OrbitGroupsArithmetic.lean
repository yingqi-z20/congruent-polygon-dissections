module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Two groups with coprime total size and symmetry order. The only
possible pair of sizes before applying the corner obstruction is {1,2n}. -/

namespace Poly.OrbitGroups

private theorem half_or_full {n a : ℕ} (hn : 0 < n) (ha : a ∣ 2*n) :
    a ≤ n ∨ a = 2*n := by
  obtain ⟨q,hq⟩ := ha
  rcases (show q = 0 ∨ q = 1 ∨ 2 ≤ q by omega) with rfl|rfl|h
  · simp at hq
    omega
  · right
    simpa using hq.symm
  · left
    have he := Nat.mul_le_mul_left a h
    omega

theorem two_sizes {k n a b : ℕ} (hn : 0 < n) (hk : n+2 < k) (hc : k.Coprime (2*n))
    (hs : a+b = k)
    (ax : ∃ x y, a*x+b*y = 2*n ∧ k*x < 2*n)
    (bx : ∃ x y, a*x+b*y = 2*n ∧ 2*n < k*x)
    (ay : ∃ x y, a*x+b*y = 2*n ∧ k*y < 2*n)
    (by' : ∃ x y, a*x+b*y = 2*n ∧ 2*n < k*y) :
    a = 1 ∧ b = 2*n ∨ a = 2*n ∧ b = 1 := by
  obtain ⟨x₁,y₁,h₁,hx₁⟩ := ax
  obtain ⟨x₂,y₂,h₂,hx₂⟩ := bx
  obtain ⟨x₃,y₃,h₃,hy₃⟩ := ay
  obtain ⟨x₄,y₄,h₄,hy₄⟩ := by'
  have hcop : a.Coprime b := by
    have ha := Nat.gcd_dvd_left a b
    have hb := Nat.gcd_dvd_right a b
    have h := Nat.dvd_gcd (show a.gcd b ∣ k by rw [← hs]; exact Nat.dvd_add ha hb)
      (show a.gcd b ∣ 2*n by
        rw [← h₁]
        exact Nat.dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _))
    rw [hc.gcd_eq_one] at h
    exact Nat.dvd_one.mp h
  rcases le_total k (2*n) with h|h
  · have hx : 2 ≤ x₂ := by
      by_contra! hu
      have := Nat.mul_le_mul_left k (show x₂ ≤ 1 by omega)
      omega
    have hy : 2 ≤ y₄ := by
      by_contra! hu
      have := Nat.mul_le_mul_left k (show y₄ ≤ 1 by omega)
      omega
    have ha : a ≤ n := by have := Nat.mul_le_mul_left a hx; omega
    have hb : b ≤ n := by have := Nat.mul_le_mul_left b hy; omega
    have hx' : x₁ < x₂ := lt_of_mul_lt_mul_left (hx₁.trans hx₂) k.zero_le
    have hd : b ∣ x₂-x₁ := hcop.symm.dvd_of_dvd_mul_left (by
      rw [show a*(x₂-x₁) = b*(y₁-y₂) by rw [Nat.mul_sub,Nat.mul_sub]; omega]
      exact dvd_mul_right _ _)
    have hle : b ≤ x₂ := (Nat.le_of_dvd (Nat.sub_pos_of_lt hx') hd).trans (Nat.sub_le _ _)
    have hab : a*b ≤ 2*n := (Nat.mul_le_mul_left a hle).trans (by omega)
    have hh := Nat.mul_le_mul_left (n-a) hb
    rw [Nat.sub_mul,Nat.sub_mul] at hh
    have hgt := Nat.mul_lt_mul_of_pos_left hk hn
    rw [← hs] at hgt
    nlinarith
  · have hx : x₁ = 0 := by
      by_contra! hne
      exact hx₁.not_ge (h.trans (Nat.le_mul_of_pos_right k (Nat.pos_of_ne_zero hne)))
    have hy : y₃ = 0 := by
      by_contra! hne
      exact hy₃.not_ge (h.trans (Nat.le_mul_of_pos_right k (Nat.pos_of_ne_zero hne)))
    have ha : a ∣ 2*n := ⟨x₃,by simpa [hy] using h₃.symm⟩
    have hb : b ∣ 2*n := ⟨y₁,by simpa [hx] using h₁.symm⟩
    rcases half_or_full hn ha with h₁|h₁
    · rcases half_or_full hn hb with h₂|h₂
      · have he : k = 2*n := by omega
        have := hc.eq_one_of_dvd (dvd_of_eq he)
        omega
      · exact .inl ⟨hcop.eq_one_of_dvd (h₂.symm ▸ ha),h₂⟩
    · exact .inr ⟨h₁,hcop.symm.eq_one_of_dvd (h₁.symm ▸ hb)⟩

end Poly.OrbitGroups
