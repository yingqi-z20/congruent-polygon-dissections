module

public import Poly.HexStripCounts

@[expose] public section

/-! Parity from the two neighboring direction equations in an octagon. -/

noncomputable section
namespace Poly.HexStrip
variable {k m : ℕ}

namespace Rows
variable (R : Rows 4 k m)

private theorem signed_eq (i : Fin 4) :
    R.signed i = (R.pop i : ℤ) - 2*R.copies i true := by
  rw [signed,R.pop_split]
  push_cast
  ring

private theorem sq_even (A B C x y z : ℤ)
    (h : (2*B-(A+C))*((B-2*y)-(A-2*x)) = (A+B-(A+C))*((C-2*z)-(A-2*x))) :
    2 ∣ (A+C)^2 := by
  refine ⟨(A+B-(A+C))*(x-z-A) - (2*B-(A+C))*(x-y-A) - (B-(A+C))*(A+B),?_⟩
  linear_combination h

include R in
theorem octagon_four : 4 ∣ k := by
  have hp : 4 * (R.pop 0 + R.pop 2) = 2*k := by
    simpa only [zero_add] using R.perp_pop (r := 2) (by decide) (by decide) 0
  obtain ⟨a,ha⟩ := R.counts.balance 1 (by decide)
  have h₀ := ha 0
  have h₁ := ha 1
  have hp' : (4:ℝ) * (R.pop 0 + R.pop 2) = 2*k := by exact_mod_cast hp
  simp only [counts,Nat.cast_ofNat,zero_add,show (1:Fin 4)+1 = 2 by decide] at h₀ h₁
  have e : (2*(R.pop 1:ℝ)-(R.pop 0+R.pop 2))*(R.signed 1 - R.signed 0 : ℝ) =
      ((R.pop 0:ℝ)+R.pop 1-(R.pop 0+R.pop 2))*(R.signed 2 - R.signed 0 : ℝ) := by
    linear_combination ((R.signed 1:ℝ) - R.signed 0) / 4 * (h₀ + h₁ - 2 * hp') -
      ((R.signed 2:ℝ) - R.signed 0) / 4 * (h₀ - hp')
  have h : (2*(R.pop 1:ℤ)-(R.pop 0+R.pop 2))*(R.signed 1 - R.signed 0) =
      ((R.pop 0:ℤ)+R.pop 1-(R.pop 0+R.pop 2))*(R.signed 2 - R.signed 0) := by exact_mod_cast e
  simp only [R.signed_eq] at h
  have hs : 2 ∣ (R.pop 0 + R.pop 2)^2 := by exact_mod_cast sq_even _ _ _ _ _ _ h
  have he := Nat.prime_two.dvd_of_dvd_pow hs
  omega
end Rows

theorem StripDissection.octagon_four (h : StripDissection 8 k) : 4 ∣ k := by
  change StripDissection (2*4) k at h
  obtain ⟨D,⟨S⟩⟩ := h
  exact (S.rows D (by decide)).octagon_four

end Poly.HexStrip
