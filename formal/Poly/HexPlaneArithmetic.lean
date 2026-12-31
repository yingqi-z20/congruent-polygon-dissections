module

public import Poly.HexPlaneArrows

@[expose] public section

/-! Elementary lattice arithmetic for the projected grids. -/

noncomputable section
namespace Poly.HexArrows

def OnGrid (p : ℕ) (x : ℝ) : Prop := ∃ z : ℤ, p*x = z

namespace OnGrid
variable {p q : ℕ} {x y : ℝ}

theorem zero (p : ℕ) : OnGrid p 0 := ⟨0,by simp⟩
theorem one (p : ℕ) : OnGrid p 1 := ⟨p,by simp⟩

theorem add (a : OnGrid p x) (b : OnGrid p y) : OnGrid p (x+y) := by
  obtain ⟨r,hr⟩ := a
  obtain ⟨s,hs⟩ := b
  exact ⟨r+s,by rw [mul_add,hr,hs,Int.cast_add]⟩

theorem sub (a : OnGrid p x) (b : OnGrid p y) : OnGrid p (x-y) := by
  obtain ⟨r,hr⟩ := a
  obtain ⟨s,hs⟩ := b
  exact ⟨r-s,by rw [mul_sub,hr,hs,Int.cast_sub]⟩

theorem neg (a : OnGrid p x) : OnGrid p (-x) := by
  obtain ⟨r,hr⟩ := a
  exact ⟨-r,by rw [mul_neg,hr,Int.cast_neg]⟩

theorem shift (a : OnGrid p y) : OnGrid p (x+y) ↔ OnGrid p x :=
  ⟨fun h => by simpa only [add_sub_cancel_right] using h.sub a,fun h => h.add a⟩

theorem length (h : (p:ℝ)*|x| = 1) : OnGrid p x := by
  rcases le_total 0 x with hx|hx
  · exact ⟨1,by rwa [abs_of_nonneg hx,← Int.cast_one] at h⟩
  · rw [abs_of_nonpos hx,mul_neg] at h
    exact ⟨-1,by push_cast; linarith⟩

theorem coprime (h : Nat.Coprime p q) (a : OnGrid p x) (b : OnGrid q x) : OnGrid 1 x := by
  obtain ⟨r,hr⟩ := a
  obtain ⟨s,hs⟩ := b
  have e := Nat.gcd_eq_gcd_ab p q
  rw [show Nat.gcd p q = 1 from h] at e
  have e' := congrArg (Int.cast (R := ℝ)) e
  push_cast at e'
  refine ⟨r*Nat.gcdA p q + s*Nat.gcdB p q,?_⟩
  push_cast
  linear_combination x * e' + (Nat.gcdA p q : ℝ) * hr + (Nat.gcdB p q : ℝ) * hs

theorem unit_interval (hx : 0 ≤ x) (hx' : x ≤ 1) : OnGrid 1 x ↔ x = 0 ∨ x = 1 := by
  constructor
  · rintro ⟨z,h⟩
    simp only [Nat.cast_one,one_mul] at h
    rw [h] at hx hx' ⊢
    have h1 : 0 ≤ z := by exact_mod_cast hx
    have h2 : z ≤ 1 := by exact_mod_cast hx'
    rcases (show z = 0 ∨ z = 1 by omega) with h|h <;> simp [h]
  · rintro (rfl|rfl)
    · exact zero _
    · exact one _

end OnGrid
end Poly.HexArrows
