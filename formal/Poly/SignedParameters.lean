module

public import Poly.SignedRoots

@[expose] public section

/-! Explicit choices of the translation scale. The positive powers of
√2−1 tend to zero, and their integer multiples meet any prescribed
open interval. Every such multiple belongs to ℤ[√2]. -/

noncomputable section
namespace Poly.Signed
open Complex

def param (a b : ℤ) : ℝ := a + b * Real.sqrt 2

theorem param_mem (a b : ℤ) : (param a b : ℂ) ∈ coeff 8 := by
  have hi (z : ℤ) : (z:ℂ) ∈ coeff 8 := by simp
  have hs : (Real.sqrt 2 : ℂ) ∈ coeff 8 := by
    simpa only [Nat.cast_ofNat] using sqrt_mem 2
  rw [param,ofReal_add,ofReal_mul,ofReal_intCast,ofReal_intCast]
  exact (coeff 8).add_mem (hi a) ((coeff 8).mul_mem (hi b) hs)

theorem small_power (j : ℕ) : ∃ a b : ℤ, (Real.sqrt 2-1)^j = param a b := by
  induction j with
  | zero => exact ⟨1,0,by simp [param]⟩
  | succ j ih =>
    obtain ⟨a,b,h⟩ := ih
    refine ⟨2*b-a,a-b,?_⟩
    rw [pow_succ,h,param,param]
    push_cast
    linear_combination (b:ℝ) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

theorem param_dense {l u : ℝ} (h : l < u) : ∃ a b : ℤ, l < param a b ∧ param a b < u := by
  have ht : Real.sqrt 2-1 < 1 := by
    linarith [(Real.sqrt_lt' (show (0:ℝ) < 2 by norm_num)).mpr (show 2 < (2:ℝ)^2 by norm_num)]
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr h) ht
  obtain ⟨a,b,he⟩ := small_power j
  have hp : 0 < param a b := he ▸ pow_pos (sub_pos.mpr Real.one_lt_sqrt_two) j
  rw [he] at hj
  let m : ℤ := ⌊l / param a b⌋
  have hl : l < ((m:ℝ)+1) * param a b := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
  have hu : (m:ℝ) * param a b ≤ l := (le_div_iff₀ hp).mp (Int.floor_le _)
  refine ⟨(m+1)*a,(m+1)*b,?_⟩
  have hx : param ((m+1)*a) ((m+1)*b) = ((m:ℝ)+1)*param a b := by
    unfold param
    push_cast
    ring
  rw [hx]
  exact ⟨hl,by linarith⟩

def stepSize (q : ℕ) (a b : ℤ) : ℝ := (2*(q:ℝ)*param a b)⁻¹

theorem step_dense {q : ℕ} (hq : 0 < q) {l u : ℝ} (hl : 0 < l) (h : l < u) :
    ∃ a b : ℤ, 0 < param a b ∧ l < stepSize q a b ∧ stepSize q a b < u := by
  have hu : 0 < u := hl.trans h
  have ht : 0 < 2*(q:ℝ) := by positivity
  have he : u⁻¹/(2*q:ℝ) < l⁻¹/(2*q:ℝ) :=
    div_lt_div_of_pos_right ((inv_lt_inv₀ hu hl).mpr h) ht
  obtain ⟨a,b,ha,hb⟩ := param_dense he
  have hp : 0 < param a b := lt_trans (by positivity) ha
  refine ⟨a,b,hp,?_,?_⟩
  · have h' := (lt_div_iff₀ ht).mp hb
    rw [mul_comm] at h'
    simpa only [inv_inv,stepSize] using (inv_lt_inv₀ (inv_pos.mpr hl) (mul_pos ht hp)).mpr h'
  · have h' := (div_lt_iff₀ ht).mp ha
    rw [mul_comm] at h'
    simpa only [inv_inv,stepSize] using (inv_lt_inv₀ (mul_pos ht hp) (inv_pos.mpr hu)).mpr h'

theorem param_mem_conductor (p : ℕ) {q : ℕ} (hq : 0 < q) (a b : ℤ) :
    (param a b : ℂ) ∈ coeff (conductor p q) :=
  coeff_mono (conductor_pos p hq) (Nat.dvd_mul_right _ _) (param_mem a b)

end Poly.Signed
