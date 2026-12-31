module

public import Poly.DiameterSum
public import Poly.DenomBasic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

@[expose] public section

/-! Algebraic-integer weights for the endpoint obstruction. -/

noncomputable section
namespace Poly.Diam
open Hepta Set Complex Function Denom
open scoped ComplexConjugate

variable {n : ℕ} {a b c d u x y z : ℂ}

abbrev Intg (z : ℂ) : Prop := IsIntegral ℤ z

theorem root_intg (hn : 0 < n) (hu : u ^ n = 1) : Intg u :=
  IsIntegral.of_pow hn (by rw [hu]; exact isIntegral_one)

theorem intg_conj (h : Intg x) : Intg (conj x) :=
  h.map (starRingEnd ℂ).toIntAlgHom

theorem good_intg (n : ℕ) (h : Intg x) : good n x := by
  unfold good
  exact (isIntegral_natCast _).mul (by rw [sq]; exact h.mul h)

theorem good_add (hx : good n x) (hy : good n y) : good n (x + y) := by
  have hxy : Intg ((N n : ℂ) * x * y) := by
    apply IsIntegral.of_pow (show 0 < 2 by decide)
    rw [show ((N n : ℂ) * x * y) ^ 2 = (N n * x ^ 2) * (N n * y ^ 2) by ring]
    exact IsIntegral.mul hx hy
  unfold good at *
  rw [show (N n : ℂ) * (x + y) ^ 2 =
    N n * x ^ 2 + N n * x * y + N n * x * y + N n * y ^ 2 by ring]
  exact ((hx.add hxy).add hxy).add hy

theorem good_neg (hx : good n x) : good n (-x) := by
  simpa [good] using hx

def budget (n : ℕ) : AddSubgroup ℂ where
  carrier := {x | good n x}
  zero_mem' := good_intg n isIntegral_zero
  add_mem' := good_add
  neg_mem' := good_neg

@[simp] theorem mem_budget : x ∈ budget n ↔ good n x := Iff.rfl

theorem good_mul (hx : good n x) (hy : Intg y) : good n (x * y) := by
  unfold good
  rw [mul_pow, ← mul_assoc]
  exact IsIntegral.mul hx (by rw [sq]; exact hy.mul hy)

theorem good_conj (hx : good n x) : good n (conj x) := by
  simpa only [good, Intg, map_mul, map_natCast, map_pow] using intg_conj hx

/-- Twice the determinant, multiplied by the imaginary unit. -/
def wedge (x y : ℂ) : ℂ := conj x * y - x * conj y

@[simp] theorem wedge_zero_left (x : ℂ) : wedge 0 x = 0 := by simp [wedge]
@[simp] theorem wedge_zero_right (x : ℂ) : wedge x 0 = 0 := by simp [wedge]
@[simp] theorem wedge_self (x : ℂ) : wedge x x = 0 := by simp [wedge, mul_comm]
theorem wedge_swap (x y : ℂ) : wedge x y = -wedge y x := by simp [wedge, mul_comm]
theorem wedge_add_left (x y z : ℂ) : wedge (x + y) z = wedge x z + wedge y z := by
  simp only [wedge, map_add]; ring
theorem wedge_sub_left (x y z : ℂ) : wedge (x - y) z = wedge x z - wedge y z := by
  simp only [wedge, map_sub]; ring
theorem wedge_add_right (x y z : ℂ) : wedge x (y + z) = wedge x y + wedge x z := by
  simp only [wedge, map_add]; ring
theorem wedge_sub_right (x y z : ℂ) : wedge x (y - z) = wedge x y - wedge x z := by
  simp only [wedge, map_sub]; ring
@[simp] theorem wedge_neg (x y : ℂ) : wedge (-x) (-y) = wedge x y := by simp [wedge]

theorem wedge_turn (hu : ‖u‖ = 1) (x y : ℂ) : wedge (u * x) (u * y) = wedge x y := by
  have he : u * conj u = 1 := by rw [mul_conj, ← Complex.sq_norm, hu]; simp
  unfold wedge
  rw [map_mul, map_mul]
  linear_combination (conj x * y - x * conj y) * he

theorem wedge_intg (hx : Intg x) (hy : Intg y) : Intg (wedge x y) :=
  ((intg_conj hx).mul hy).sub (hx.mul (intg_conj hy))

theorem wedge_good (hx : good n x) (hy : Intg y) : good n (wedge x y) :=
  (budget n).sub_mem (good_mul (good_conj hx) hy) (good_mul hx (intg_conj hy))

/-- The foot of the perpendicular from the origin to the line of direction d through z. -/
def foot (d z : ℂ) : ℂ := z - ((z/d).re : ℂ) * d

theorem foot_eq (hd : d ≠ 0) (z : ℂ) : foot d z = (height d z : ℂ) * I * d := by
  have hv : ((z/d).re : ℂ) + ((z/d).im : ℂ) * I = z/d := re_add_im _
  have hm := congrArg (fun w : ℂ => w*d) hv
  rw [add_mul, div_mul_cancel₀ _ hd] at hm
  unfold foot
  exact sub_eq_iff_eq_add'.mpr hm.symm

theorem foot_same (hd : d ≠ 0) (h : height d x = height d y) : foot d x = foot d y := by
  rw [foot_eq hd, foot_eq hd, h]

theorem foot_add (d x y : ℂ) : foot d (x + y) = foot d x + foot d y := by
  simp only [foot, add_div, add_re, ofReal_add]; ring
theorem foot_sub (d x y : ℂ) : foot d (x - y) = foot d x - foot d y := by
  simp only [foot, sub_div, sub_re, ofReal_sub]; ring
@[simp] theorem foot_neg (d x : ℂ) : foot d (-x) = -foot d x := by
  simp [foot, neg_div, neg_mul]; abel
@[simp] theorem foot_neg_dir (d x : ℂ) : foot (-d) x = foot d x := by
  simp [foot, div_neg]
@[simp] theorem foot_zero (d : ℂ) : foot d 0 = 0 := by simp [foot]
theorem foot_turn (hu : u ≠ 0) (d x : ℂ) : foot (u*d) (u*x) = u * foot d x := by
  unfold foot
  rw [mul_div_mul_left _ _ hu]; ring

theorem foot_parallel (d x y : ℂ) : wedge (x - foot d x) (y - foot d y) = 0 := by
  simp only [foot, sub_sub_cancel, wedge, map_mul, conj_ofReal]; ring

theorem wedge_of_parallel (h : foot d x = 0) (y : ℂ) :
    wedge x y = wedge x (foot d y) := by
  have he := foot_parallel d x y
  rwa [h, sub_zero, wedge_sub_right, sub_eq_zero] at he

def areaWeight (d z : ℂ) : ℂ := wedge (foot d z) z

/-- Under translation, the area weight changes by a direction-independent
term and a constant on each line. -/
theorem areaWeight_shift (d z t : ℂ) :
    areaWeight d (z+t) - areaWeight d z - wedge t z =
      wedge (foot d z) t + wedge (foot d t - t) (foot d z) + wedge (foot d t) t := by
  simp only [areaWeight, foot_add, wedge_add_left, wedge_add_right, wedge_sub_left]
  have h := foot_parallel d t z
  simp only [wedge_sub_left, wedge_sub_right] at h
  linear_combination -h

end Poly.Diam
