module

public import Poly.DiameterWeights
public import Poly.DenomRep

@[expose] public section

/-! Representatives modulo translations by algebraic integers.
For a fixed direction, lines are indexed by their perpendicular feet. -/

noncomputable section
namespace Poly.Diam
open Hepta Set Complex Function Denom
open scoped ComplexConjugate
variable {n : ℕ} {d x y z s : ℂ}

theorem foot_idem (hd : d ≠ 0) (x : ℂ) : foot d (foot d x) = foot d x := by
  rw [foot_eq hd x, foot, mul_div_cancel_right₀ _ hd]
  simp

open Classical in
def chooseZero (S : Set ℂ) : ℂ :=
  if 0 ∈ S then 0 else if h : S.Nonempty then h.choose else 0

private theorem chooseZero_mem {S : Set ℂ} (h : S.Nonempty) : chooseZero S ∈ S := by
  unfold chooseZero
  split
  · assumption
  · exact h.choose_spec

private theorem chooseZero_zero {S : Set ℂ} (h : 0 ∈ S) : chooseZero S = 0 := by
  unfold chooseZero
  rw [ite_eq_left h]

def lineOrbit (d z : ℂ) := {u | ∃ t : ℂ, Intg t ∧ foot d z - foot d t = u}

private theorem lineOrbit_ne (d z : ℂ) : (lineOrbit d z).Nonempty :=
  ⟨_, 0, isIntegral_zero, rfl⟩

private theorem lineOrbit_shift (d z : ℂ) (hs : Intg s) :
    lineOrbit d (z+s) = lineOrbit d z := by
  ext u
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t-s, ht.sub hs, ?_⟩
    rw [foot_sub, foot_add]
    abel
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t+s, ht.add hs, ?_⟩
    rw [foot_add, foot_add]
    abel

def lifts (d z : ℂ) : Set ℂ :=
  {t | Intg t ∧ foot d z - foot d t = chooseZero (lineOrbit d z)}

/-- The same shift is selected throughout each line. We need its
perpendicular component to transform naturally under integral shifts. -/
def lineShift (d z : ℂ) : ℂ := chooseZero (lifts d z)

private theorem lineShift_mem (d z : ℂ) : lineShift d z ∈ lifts d z :=
  chooseZero_mem (chooseZero_mem (lineOrbit_ne d z) :
    chooseZero (lineOrbit d z) ∈ lineOrbit d z)

theorem lineShift_intg (d z : ℂ) : Intg (lineShift d z) := (lineShift_mem d z).1

@[simp] theorem lineShift_zero (d : ℂ) : lineShift d 0 = 0 := by
  have h : (0 : ℂ) ∈ lineOrbit d 0 := ⟨0, isIntegral_zero, sub_self _⟩
  exact chooseZero_zero (show (0 : ℂ) ∈ lifts d 0 from
    ⟨isIntegral_zero, (sub_self _).trans (chooseZero_zero h).symm⟩)

theorem lineShift_same (h : foot d x = foot d y) : lineShift d x = lineShift d y := by
  unfold lineShift lifts lineOrbit
  simp only [h]

theorem lineShift_add (d z : ℂ) (hs : Intg s) :
    foot d (lineShift d (z+s)) = foot d (lineShift d z) + foot d s := by
  have he := (lineShift_mem d (z+s)).2
  rw [lineOrbit_shift d z hs, foot_add, ← (lineShift_mem d z).2] at he
  linear_combination -he

/-- Representatives for points modulo algebraic integers, equivariant
under rotations outside the exceptional denominator group. -/
structure Reps (n : ℕ) where
  c : ℂ → ℂ
  zero : c 0 = 0
  diff : ∀ z, Intg (z - c z)
  shift : ∀ z s, Intg s → c (z+s) = c z
  rotate : ∀ u z, u^n = 1 → ¬good n z → c (u*z) = u*c z

theorem reps_exist (ho : Odd n) : Nonempty (Reps n) := by
  obtain ⟨c, hz, hd, hs, hr⟩ := exists_rep ho
  exact ⟨⟨c, hz, hd, hs, hr⟩⟩

namespace Reps
variable (R : Reps n)

theorem vanishes (hx : Intg x) : R.c x = 0 := by
  simpa [R.zero] using R.shift 0 _ hx

theorem lineShift_c (d z : ℂ) :
    foot d (z - R.c z + lineShift d (R.c z)) = foot d (lineShift d z) := by
  have h := lineShift_add d (R.c z) (R.diff z)
  rw [add_sub_cancel, add_comm] at h
  rw [foot_add, ← h]

open Classical in
def correction (z : ℂ) : ℂ := if good n z then 0 else wedge z (R.c z)

theorem correction_turn (hn : 0 < n) {u : ℂ} (hu : u^n = 1) (z : ℂ) :
    R.correction (u*z) = R.correction z := by
  have hnrm := norm_eq_one_of_pow_eq_one hu hn.ne'
  have hne := norm_ne_zero_iff.mp (hnrm.trans_ne one_ne_zero)
  have he : good n (u*z) ↔ good n z := by
    constructor
    · intro h
      have hg := good_mul h (root_intg hn (show (u⁻¹)^n = 1 by rw [inv_pow, hu, inv_one]))
      rwa [mul_comm u z, mul_inv_cancel_right₀ hne] at hg
    · intro h
      rw [mul_comm]
      exact good_mul h (root_intg hn hu)
  unfold correction
  rw [he]
  split
  · rfl
  · rename_i hz
    rw [R.rotate u z hu hz, wedge_turn hnrm]

theorem correction_good (z : ℂ) :
    wedge z (R.c z) - R.correction z ∈ budget n := by
  unfold correction
  split
  · rename_i hz
    rw [sub_zero]
    have h := wedge_good hz (R.diff z).neg
    rwa [neg_sub, wedge_sub_right, wedge_self, sub_zero] at h
  · rw [sub_self]
    exact (budget n).zero_mem

end Reps
end Poly.Diam
