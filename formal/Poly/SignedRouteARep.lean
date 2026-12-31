module

public import Poly.SignedRouteBase

@[expose] public section

/-! Reduction modulo the square lattice with generators a and I*a.
A half-open fundamental square with one vertex at zero avoids all
tie choices. The estimates allow this harmless change of origin. -/

noncomputable section
namespace Poly.Signed.Flow.Graph.Square
open Set Hepta Complex

variable {a x : ℂ} {ρ t : ℝ} {h : ℕ}

theorem basis_ne (ht : 0 < t) (hh : 1 < h) : basis t h ≠ 0 :=
  mul_ne_zero (ofReal_ne_zero.mpr ht.ne')
    (sub_ne_zero.mpr ((root_primitive (by omega)).ne_one (by omega)).symm)

def frac (z : ℂ) : ℂ := ofReal (Int.fract z.re) + I * ofReal (Int.fract z.im)

def rep (a x : ℂ) : ℂ := a * frac (x/a)

def ix (a x : ℂ) : ℤ := ⌊(x/a).re⌋

def iy (a x : ℂ) : ℤ := ⌊(x/a).im⌋

def height (ρ : ℝ) (a : ℂ) := ⌈2*ρ/‖a‖+1⌉₊

theorem frac_formula (z : ℂ) :
    frac z = z - (⌊z.re⌋:ℂ) - I*(⌊z.im⌋:ℂ) := by
  simp only [frac,Int.fract,ofReal_sub,ofReal_intCast]
  linear_combination re_add_im z

theorem rep_formula (ha : a ≠ 0) (x : ℂ) :
    rep a x = x - (ix a x:ℂ)*a - (iy a x:ℂ)*(I*a) := by
  rw [rep,frac_formula,mul_sub,mul_sub,mul_div_cancel₀ _ ha]
  unfold ix iy
  ring

theorem rep_add (ha : a ≠ 0) (x y : ℂ) : rep a (rep a x + y) = rep a (x+y) := by
  have h : (rep a x + y)/a = (x+y)/a - (ix a x:ℂ) - I*(iy a x:ℂ) := by
    rw [rep_formula ha]
    field_simp
    ring
  change a * frac ((rep a x+y)/a) = a * frac ((x+y)/a)
  rw [h]
  simp [frac,Int.fract_sub_intCast]

theorem frac_norm (z : ℂ) : ‖frac z‖ ≤ 2 := by
  apply (norm_add_le ..).trans
  simp only [norm_mul,norm_I,one_mul,norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Int.fract_nonneg (_:ℝ))]
  linarith [Int.fract_lt_one z.re,Int.fract_lt_one z.im]

theorem rep_norm (a x : ℂ) : ‖rep a x‖ ≤ 2*‖a‖ := by
  rw [rep,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (frac_norm _) (norm_nonneg _)

private theorem floor_bound {r : ℝ} (ha : a ≠ 0) (hx : ‖x‖ ≤ 2*ρ) (hr : |r| ≤ ‖x/a‖) :
    ⌊r⌋.natAbs ≤ height ρ a ∧ (⌊r⌋.natAbs:ℝ)*‖a‖ ≤ 2*ρ+‖a‖ := by
  have ha' := norm_pos_iff.mpr ha
  rw [norm_div] at hr
  have hb := hr.trans (div_le_div_of_nonneg_right hx ha'.le)
  have he : (⌊r⌋.natAbs:ℝ) = |(⌊r⌋:ℝ)| := by
    rw [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
  have hu : (⌊r⌋.natAbs:ℝ) ≤ 2*ρ/‖a‖+1 := by
    rw [he,abs_le]
    rw [abs_le] at hb
    constructor <;> linarith [Int.floor_le r,Int.lt_floor_add_one r]
  constructor
  · exact_mod_cast hu.trans (Nat.le_ceil _)
  · have h := mul_le_mul_of_nonneg_right hu ha'.le
    rwa [add_mul,div_mul_cancel₀ _ ha'.ne',one_mul] at h

theorem ix_bound (ha : a ≠ 0) (hx : ‖x‖ ≤ 2*ρ) :
    (ix a x).natAbs ≤ height ρ a ∧ ((ix a x).natAbs:ℝ)*‖a‖ ≤ 2*ρ+‖a‖ :=
  floor_bound ha hx (abs_re_le_norm _)

theorem iy_bound (ha : a ≠ 0) (hx : ‖x‖ ≤ 2*ρ) :
    (iy a x).natAbs ≤ height ρ a ∧ ((iy a x).natAbs:ℝ)*‖a‖ ≤ 2*ρ+‖a‖ :=
  floor_bound ha hx (abs_im_le_norm _)

end Poly.Signed.Flow.Graph.Square
