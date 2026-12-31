module

public import Poly.Denom

@[expose] public section

/-! Representatives modulo algebraic integers, equivariant under the
rotations on orbits where the stabilizer is trivial. -/

noncomputable section
namespace Poly.Denom

variable {n : ℕ} {u v z s y : ℂ}

private theorem unit_ne (ho : Odd n) (hu : u^n = 1) : u ≠ 0 := by
  rintro rfl
  rw [zero_pow ho.pos.ne'] at hu
  exact zero_ne_one hu

private theorem unit_int (ho : Odd n) (hu : u^n = 1) : IsIntegral ℤ u :=
  IsIntegral.of_pow ho.pos (by rw [hu]; exact isIntegral_one)

private theorem inv_unit (hu : u^n = 1) : (u⁻¹)^n = 1 := by rw [inv_pow, hu, inv_one]

private theorem mul_unit (hu : u^n = 1) (hv : v^n = 1) : (u*v)^n = 1 := by rw [mul_pow, hu, hv, mul_one]

/-- Select from a nonempty set using only the set itself. In the orbit of
the zero class, prefer zero. -/
private def select (S : Set ℂ) : ℂ := by
  classical
  exact if 0 ∈ S then 0 else if h : S.Nonempty then h.choose else 0

private theorem select_mem {S : Set ℂ} (h : S.Nonempty) : select S ∈ S := by
  classical
  unfold select
  split
  · assumption
  · exact h.choose_spec

private def orbit (n : ℕ) (z : ℂ) : Set ℂ :=
  {y | ∃ u : ℂ, u^n = 1 ∧ IsIntegral ℤ (u*z-y)}

private theorem orbit_nonempty (n : ℕ) (z : ℂ) : (orbit n z).Nonempty :=
  ⟨z, 1, one_pow _, by rw [one_mul, sub_self]; exact isIntegral_zero⟩

private theorem shift_iff (ho : Odd n) (hu : u^n = 1) (hs : IsIntegral ℤ s) :
    IsIntegral ℤ (u*(z+s)-y) ↔ IsIntegral ℤ (u*z-y) := by
  have ht := (unit_int ho hu).mul hs
  rw [show u*(z+s)-y = (u*z-y)+u*s by ring]
  exact ⟨fun h => by simpa using h.sub ht, fun h => h.add ht⟩

private theorem shift_orbit (ho : Odd n) (z : ℂ) (hs : IsIntegral ℤ s) :
    orbit n (z+s) = orbit n z := by
  ext y
  constructor
  · rintro ⟨u,hu,h⟩
    exact ⟨u,hu,(shift_iff ho hu hs).mp h⟩
  · rintro ⟨u,hu,h⟩
    exact ⟨u,hu,(shift_iff ho hu hs).mpr h⟩

private theorem rotate_orbit (ho : Odd n) (hu : u^n = 1) (z : ℂ) :
    orbit n (u*z) = orbit n z := by
  ext y
  constructor
  · rintro ⟨v,hv,h⟩
    exact ⟨v*u,mul_unit hv hu, by rw [mul_assoc]; exact h⟩
  · rintro ⟨v,hv,h⟩
    refine ⟨v*u⁻¹,mul_unit hv (inv_unit hu),?_⟩
    rw [mul_assoc, inv_mul_cancel_left₀ (unit_ne ho hu)]
    exact h

private def spins (n : ℕ) (z : ℂ) : Set ℂ :=
  {u | u^n = 1 ∧ IsIntegral ℤ (u*z - select (orbit n z))}

private theorem spin_mem (n : ℕ) (z : ℂ) : select (spins n z) ∈ spins n z :=
  select_mem (select_mem (orbit_nonempty n z) : select (orbit n z) ∈ orbit n z)

private theorem spin_shift (ho : Odd n) (z : ℂ) (hs : IsIntegral ℤ s) :
    spins n (z+s) = spins n z := by
  unfold spins
  rw [shift_orbit ho z hs]
  ext u
  exact and_congr_right fun hu => shift_iff ho hu hs

private theorem spin_unique (ho : Odd n) (hz : ¬ good n z)
    (hu : u ∈ spins n z) (hv : v ∈ spins n z) : u = v := by
  by_contra hne
  have h₀ := unit_ne ho hu.1
  have hn : u⁻¹*v ≠ 1 := by
    intro he
    have := congrArg (u * ·) he
    rw [mul_inv_cancel_left₀ h₀, mul_one] at this
    exact hne this.symm
  apply hz
  apply root_good ho (mul_unit (inv_unit hu.1) hv.1) hn
  have hi := (unit_int ho (inv_unit hu.1)).mul (hu.2.sub hv.2)
  rw [sub_sub_sub_cancel_right, mul_sub, inv_mul_cancel_left₀ h₀] at hi
  rw [sub_mul, one_mul, mul_assoc]
  exact hi

/-- A single choice of representatives for all cosets modulo algebraic
integers. Equivariance is required only outside the controlled class. -/
theorem exists_rep (ho : Odd n) :
    ∃ c : ℂ → ℂ, c 0 = 0 ∧ (∀ z, IsIntegral ℤ (z-c z)) ∧
      (∀ z s, IsIntegral ℤ s → c (z+s) = c z) ∧
      ∀ (u z : ℂ), u^n = 1 → ¬good n z → c (u*z) = u*c z := by
  refine ⟨fun z => (select (spins n z))⁻¹ * select (orbit n z), ?_, ?_, ?_, ?_⟩
  · have h : (0 : ℂ) ∈ orbit n 0 :=
      ⟨1, one_pow _, by rw [mul_zero, sub_zero]; exact isIntegral_zero⟩
    have hs : select (orbit n 0) = 0 := by unfold select; rw [ite_eq_left h]
    dsimp only
    rw [hs, mul_zero]
  · intro z
    have hm := spin_mem n z
    have hi := (unit_int ho (inv_unit hm.1)).mul hm.2
    rw [mul_sub, inv_mul_cancel_left₀ (unit_ne ho hm.1)] at hi
    exact hi
  · intro z s hs
    dsimp only
    rw [spin_shift ho z hs, shift_orbit ho z hs]
  · intro u z hu hz
    have hm := spin_mem n (u*z)
    have hv : select (spins n (u*z))*u ∈ spins n z := by
      refine ⟨mul_unit hm.1 hu, ?_⟩
      rw [mul_assoc, ← rotate_orbit ho hu z]
      exact hm.2
    have he := spin_unique ho hz hv (spin_mem n z)
    dsimp only
    rw [rotate_orbit ho hu z, ← he, mul_inv_rev, ← mul_assoc, mul_inv_cancel_left₀ (unit_ne ho hu)]

end Poly.Denom
