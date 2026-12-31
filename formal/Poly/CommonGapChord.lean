module

public import Poly.CommonGapConstants

@[expose] public section

/-! Chord lengths, the side length, and the gap to the second largest
chord in a regular polygon with an odd number of sides. -/

noncomputable section
namespace Poly.TwoCenters.Gap
open Hepta Complex
open scoped Real
variable {n : ℕ} {x y : ℂ}

theorem angle_mul (hn : 3 ≤ n) : (n:ℝ) * (2*theta n) = π := by
  rw [← mul_assoc, mul_comm (n:ℝ), theta, mul_div_cancel₀]
  positivity

private theorem half_angle (hn : 3 ≤ n) (ho : Odd n) :
    ((n/2:ℕ):ℝ) * (2*theta n) = π/2 - theta n := by
  have he : 2 * ((n/2:ℕ):ℝ) + 1 = n := by
    exact_mod_cast (show 2*(n/2)+1 = n by obtain ⟨k,hk⟩ := ho; omega)
  have h := angle_mul hn
  rw [← he] at h
  linarith

private theorem root_chord (hn : 3 ≤ n) {j : ℕ} (hj : j ≤ n) :
    ‖root n ^ j - 1‖ = 2 * Real.sin (j*(2*theta n)) := by
  have hp := (angle hn).1
  have ha : 0 ≤ j*(2*theta n) := by positivity
  have hb : (j:ℝ)*(2*theta n) ≤ π :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by positivity)).trans_eq (angle_mul hn)
  have hc := Real.sin_nonneg_of_nonneg_of_le_pi ha hb
  have he : (j:ℝ) * step n = 2 * (j*(2*theta n)) := by
    unfold step theta
    ring
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), Complex.sq_norm, normSq_sub,
    ← Complex.sq_norm, crown_unit (by omega) norm_one (root_pow_crown (by omega) j)]
  simp only [map_one, mul_one, root_pow, cis, exp_ofReal_mul_I_re, he,
    Real.cos_two_mul]
  linarith [Real.sin_sq_add_cos_sq (j*(2*theta n))]

theorem diameter (hn : 3 ≤ n) (ho : Odd n) :
    Metric.diam (frame n 1) = 2*s n := by
  rw [frame_diam ho.pos, root_chord hn (by omega), half_angle hn ho, Real.sin_pi_div_two_sub, s]

theorem chord_index (hn : 3 ≤ n) (hx : x ∈ crown n 1) (hy : y ∈ crown n 1) :
    ∃ j : ℕ, j ≤ n/2 ∧ dist x y = 2*Real.sin (j*(2*theta n)) := by
  have hp : 0 < n := by omega
  let : NeZero n := ⟨hp.ne'⟩
  have hr : (x/y)^n = 1 :=
    (show (x/y)^n = 1^n from crown_div one_ne_zero hx hy).trans (one_pow _)
  obtain ⟨j, hj, he⟩ := (root_primitive hp).eq_pow_of_pow_eq_one hr
  have hs : x-y = (root n ^ j - 1)*y := by
    rw [he, sub_mul, div_mul_cancel₀ _ (crown_ne hy hp one_ne_zero), one_mul]
  rw [dist_eq_norm, hs, norm_mul, crown_unit hp norm_one hy, mul_one, root_chord hn hj.le]
  by_cases h : j ≤ n/2
  · exact ⟨j, h, rfl⟩
  refine ⟨n-j, by omega, ?_⟩
  rw [Nat.cast_sub hj.le, sub_mul, angle_mul hn, Real.sin_pi_sub]

theorem side_bound (hn : 3 ≤ n) (ho : Odd n)
    (hx : x ∈ crown n 1) (hy : y ∈ crown n 1) (hxy : x ≠ y) :
    2*beta n ≤ dist x y := by
  obtain ⟨j, hj, hd⟩ := chord_index hn hx hy
  have hp := (angle hn).1
  have hjp : (1:ℝ) ≤ j := by
    have hnz : j ≠ 0 := by
      intro h
      exact (dist_ne_zero.mpr hxy) (by simpa [h] using hd)
    exact_mod_cast (show 1 ≤ j by omega)
  have h₁ := mul_le_mul_of_nonneg_right
    (show (j:ℝ) ≤ ((n/2:ℕ):ℝ) by exact_mod_cast hj) (show 0 ≤ 2*theta n by positivity)
  rw [half_angle hn ho] at h₁
  rw [hd, beta]
  exact mul_le_mul_of_nonneg_left (Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos]) (by linarith) (le_mul_of_one_le_left (by positivity) hjp))
    zero_le_two

theorem long_chord (hn : 3 ≤ n) (ho : Odd n)
    (hx : x ∈ crown n 1) (hy : y ∈ crown n 1)
    (hl : 2*s n ≤ dist x y + 4*delta n*(K n+1)) :
    dist x y = 2*s n := by
  obtain ⟨j, hj, hd⟩ := chord_index hn hx hy
  rcases hj.eq_or_lt with h | h
  · rw [hd, h, half_angle hn ho, Real.sin_pi_div_two_sub, s]
  have hp := (angle hn).1
  have h₁ := mul_le_mul_of_nonneg_right
    (show (j:ℝ)+1 ≤ ((n/2:ℕ):ℝ) by exact_mod_cast h) (show 0 ≤ 2*theta n by positivity)
  rw [half_angle hn ho] at h₁
  have h₂ := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(π/2) ≤ (j:ℝ)*(2*theta n) by linarith [Real.pi_pos, show 0 ≤ j*(2*theta n) by positivity])
    (show π/2-3*theta n ≤ π/2 by linarith) (by linarith)
  rw [Real.sin_pi_div_two_sub] at h₂
  linarith [chord_slack hn]

end Poly.TwoCenters.Gap
