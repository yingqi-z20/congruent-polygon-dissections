module
public import Hepta.Narrow42

/-! A short-interval argument for the traces of the three summands
opposite a pair of equal terms. -/

@[expose] public section
noncomputable section
namespace Hepta.Num
open Complex
open scoped ComplexConjugate

theorem small_cubic {x : ℝ} (hl : -1 ≤ x) (hr : x ≤ 2) :
    let u := x^2 - x
    |u*(u-1)*(u-2)| < 1 := by
  let t := x^2 - x - 1
  have ht : |t| ≤ 5/4 := by
    dsimp [t]
    apply abs_le.mpr
    constructor
    · nlinarith [sq_nonneg (2*x-1)]
    · nlinarith
  have eq : (x^2-x)*(x^2-x-1)*(x^2-x-2) = t*(t^2-1) := by dsimp [t]; ring
  dsimp only
  rw [eq,abs_mul,← sq_abs t]
  have h := abs_nonneg t
  by_cases hu : |t| < 1
  · exact lt_of_le_of_lt (mul_le_of_le_one_right h (abs_le.mpr ⟨by nlinarith,by nlinarith⟩)) hu
  have hv : |(|t|^2-1)| ≤ 9/16 := abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hv)]

variable {K : Type*} [Field K] [CharZero K] [Algebra ℚ K] [FiniteDimensional ℚ K]

def pulseTrace (x : K) := x+x⁻¹

omit [CharZero K] [Algebra ℚ K] [FiniteDimensional ℚ K] in
theorem trace_int {x : K} (hx : IsOfFinOrder x) : IsIntegral ℤ (pulseTrace x) :=
  (integer hx).add (integer (inv_fin hx))

omit [CharZero K] [FiniteDimensional ℚ K] in
theorem trace_real {x : K} (hx : IsOfFinOrder x) (σ : K →ₐ[ℚ] ℂ) :
    σ (pulseTrace x) = ((2*(σ x).re:ℝ):ℂ) := by
  rw [pulseTrace,map_add,unit_inv hx,add_conj]

omit [CharZero K] [FiniteDimensional ℚ K] in
theorem trace_le {x : K} (hx : IsOfFinOrder x) (σ : K →ₐ[ℚ] ℂ) :
    -2 ≤ 2*(σ x).re ∧ 2*(σ x).re ≤ 2 := by
  have h := abs_le.mp ((abs_re_le_norm (σ x)).trans_eq (unit_norm hx σ))
  constructor <;> linarith

omit [CharZero K] in
theorem narrow_trace {a : K} (ha : IsIntegral ℤ a) (hr : ∀ σ : K →ₐ[ℚ] ℂ,
    ∃ x : ℝ, σ a = (x:ℂ) ∧ -1 ≤ x ∧ x ≤ 2) :
    a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 ∨ a^2-a = 1 := by
  let u := a^2-a
  have hu : IsIntegral ℤ u := (ha.pow _).sub ha
  have h : u*(u-1)*(u-2) = 0 := by
    apply small ((hu.mul (hu.sub isIntegral_one)).mul (hu.sub (by
      rw [show (2:K) = 1+1 by ring]
      exact isIntegral_one.add isIntegral_one)))
    intro σ
    obtain ⟨x,hx,hl,hr⟩ := hr σ
    have he : σ (u*(u-1)*(u-2)) =
        (((x^2-x)*(x^2-x-1)*(x^2-x-2):ℝ):ℂ) := by
      simp only [u,map_mul,map_sub,map_pow,hx,map_one,map_ofNat]
      push_cast
      rfl
    rw [he,norm_real,Real.norm_eq_abs]
    exact small_cubic hl hr
  have ht : (a+1)*a*(a-1)*(a-2)*(a^2-a-1) = 0 := by
    dsimp only [u] at h
    linear_combination h
  simpa only [mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg,or_assoc] using ht

omit [CharZero K] in
theorem not_half : ¬∃ x : K, IsIntegral ℤ x ∧ x+x = 1 := by
  rintro ⟨x,hx,he⟩
  have h : x = 0 := by
    apply small hx
    intro σ
    have hp := congrArg σ he
    rw [map_add,map_one] at hp
    have hh : σ x = 1/2 := by linear_combination hp/2
    rw [hh,norm_div,norm_one,norm_ofNat]; norm_num
  simp [h] at he

end Hepta.Num
