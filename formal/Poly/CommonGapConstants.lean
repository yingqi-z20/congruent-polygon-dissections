module

public import Poly.CommonTwo

@[expose] public section

/-! The constants in pent6/双中心间隙.md, with the circumradius fixed at one.
The estimates below use the same constants as the article. -/

noncomputable section
namespace Poly.TwoCenters.Gap
open Real
variable {n : ℕ}

def theta (n : ℕ) := π / (2*(n:ℝ))
def s (n : ℕ) := cos (theta n)
def beta (n : ℕ) := sin (2*theta n)
def K (n : ℕ) := 2 / sin (theta n/2)
def R (n : ℕ) := 6*(K n+1) / beta n
def delta (n : ℕ) := min ((1-s n)^2/16)
  (min (s n*(1-cos (theta n/2))/4) (s n*beta n/(8*(K n+1))))
def epsilon (n k : ℕ) := delta n ^ 2 / (9 * R n ^ (2*k))
def scale (n j : ℕ) := delta n / R n ^ j

theorem angle (hn : 3 ≤ n) : 0 < theta n ∧ theta n ≤ π/6 := by
  have h : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  exact ⟨div_pos pi_pos (by linarith), div_le_div_of_nonneg_left pi_pos.le
    (by norm_num) (by linarith)⟩

private theorem cos_bounds {x : ℝ} (hx : 0 < x) (hy : x ≤ π/6) :
    3/4 ≤ cos x ∧ cos x < 1 := by
  constructor
  · refine le_trans ?_ (cos_le_cos_of_nonneg_of_le_pi hx.le (by linarith [pi_pos]) hy)
    rw [cos_pi_div_six]
    have hs := sq_sqrt (show 0 ≤ (3:ℝ) by norm_num)
    nlinarith [sqrt_nonneg (3:ℝ)]
  · simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (show x ≤ π by linarith [pi_pos]) hx

theorem s_bounds (hn : 3 ≤ n) : 3/4 ≤ s n ∧ s n < 1 :=
  cos_bounds (angle hn).1 (angle hn).2

theorem s_pos (hn : 3 ≤ n) : 0 < s n := by linarith [(s_bounds hn).1]

theorem beta_pos (hn : 3 ≤ n) : 0 < beta n :=
  sin_pos_of_pos_of_lt_pi (by linarith [(angle hn).1]) (by linarith [(angle hn).2, pi_pos])

theorem beta_le (n : ℕ) : beta n ≤ 1 := sin_le_one _

private theorem half (hn : 3 ≤ n) :
    (0 < sin (theta n/2) ∧ sin (theta n/2) ≤ 1/2) ∧
      (3/4 ≤ cos (theta n/2) ∧ cos (theta n/2) < 1) := by
  obtain ⟨h₀,h₁⟩ := angle hn
  refine ⟨⟨sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos]), ?_⟩,
    cos_bounds (by linarith) (by linarith)⟩
  rw [← sin_pi_div_six]
  exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos])
    (by linarith)

theorem K_bound (hn : 3 ≤ n) : 2 ≤ K n := by
  obtain ⟨h,h'⟩ := (half hn).1
  rw [K, le_div_iff₀ h]
  linarith

theorem K_pos (hn : 3 ≤ n) : 0 < K n := by linarith [K_bound hn]

theorem R_bound (hn : 3 ≤ n) : 1 < R n := by
  rw [R, lt_div_iff₀ (beta_pos hn)]
  linarith [K_bound hn, beta_le n]

theorem R_pos (hn : 3 ≤ n) : 0 < R n := by linarith [R_bound hn]

theorem delta_pos (hn : 3 ≤ n) : 0 < delta n := by
  have hs := s_pos hn
  have hβ := beta_pos hn
  have hk := K_pos hn
  have hl := sub_pos.mpr (s_bounds hn).2
  have hc := sub_pos.mpr (half hn).2.2
  rw [delta, lt_min_iff, lt_min_iff]
  exact ⟨by positivity, by positivity, by positivity⟩

theorem epsilon_pos (hn : 3 ≤ n) (k : ℕ) : 0 < epsilon n k := by
  have h := delta_pos hn
  have h' := R_pos hn
  unfold epsilon
  positivity

theorem delta_small (n : ℕ) : 16*delta n ≤ (1-s n)^2 := by
  rw [mul_comm, ← le_div_iff₀ (by norm_num : 0 < (16:ℝ))]
  exact min_le_left _ _

theorem delta_control (hn : 3 ≤ n) : 8*(K n+1)*delta n ≤ s n*beta n := by
  have hk := K_pos hn
  rw [mul_comm, ← le_div_iff₀ (by positivity : 0 < 8*(K n+1))]
  exact (min_le_right _ _).trans (min_le_right _ _)

theorem delta_slack (hn : 3 ≤ n) : 4*delta n < 1 - s n := by
  obtain ⟨h,h'⟩ := s_bounds hn
  nlinarith [delta_small n]

theorem delta_le (hn : 3 ≤ n) : delta n ≤ 1 := by
  linarith [delta_slack hn, s_pos hn]

theorem delta_beta (hn : 3 ≤ n) : delta n ≤ beta n := by
  have h₁ := mul_le_mul_of_nonneg_right (s_bounds hn).2.le (beta_pos hn).le
  have h₂ := mul_le_mul_of_nonneg_right (K_bound hn) (delta_pos hn).le
  linarith [delta_control hn, delta_pos hn]

private theorem half_sq (n : ℕ) : 1 - s n = 2 * sin (theta n/2)^2 := by
  have h := cos_two_mul (theta n/2)
  rw [mul_div_cancel₀ _ two_ne_zero] at h
  unfold s
  linarith [sin_sq_add_cos_sq (theta n/2)]

private theorem beta_form (n : ℕ) :
    beta n = 4*s n*sin (theta n/2)*cos (theta n/2) := by
  have h := sin_two_mul (theta n/2)
  rw [mul_div_cancel₀ _ two_ne_zero] at h
  rw [beta, sin_two_mul, h, s]
  ring

/-- The coefficient converting a squared radial deficit to a linear
distance at a corner suffices for the advertised bound K. -/
theorem gain (hn : 3 ≤ n) : 8*s n ≤ (2*beta n - (1-s n)) * K n := by
  obtain ⟨⟨hh,hl⟩,hc,_⟩ := half hn
  have h₁ := mul_le_mul_of_nonneg_left hc (s_pos hn).le
  have h₂ : 8*s n ≤ 16*s n*cos (theta n/2) - 4*sin (theta n/2) := by
    linarith [(s_bounds hn).1]
  rw [half_sq, beta_form, K, ← mul_div_assoc, le_div_iff₀ hh]
  linarith [mul_le_mul_of_nonneg_right h₂ hh.le]

/-- The next chord length below the diameter has a larger gap than the
combined perturbation of the two endpoints. -/
theorem chord_slack (hn : 3 ≤ n) :
    2*cos (3*theta n) + 4*delta n*(K n+1) < 2*s n := by
  obtain ⟨hh,hl⟩ := (half hn).1
  let t := sin (theta n/2)
  have hd : 4 * delta n ≤ t^4 := by
    have h := delta_small n
    rw [half_sq] at h
    unfold t
    linarith
  have hk : t * (K n+1) ≤ 3 := by
    rw [mul_add, show t*K n = 2 from mul_div_cancel₀ _ hh.ne']
    unfold t
    linarith
  have h₁ : 4*delta n*(K n+1) < 4*t^2 := by
    calc
      _ ≤ t^4 * (K n+1) := mul_le_mul_of_nonneg_right hd (by linarith [K_pos hn])
      _ = t^3 * (t * (K n+1)) := by ring
      _ ≤ t^3 * 3 := mul_le_mul_of_nonneg_left hk (pow_nonneg hh.le _)
      _ < 4*t^2 := by
        have : 3*t < 4 := by unfold t; linarith
        linarith [mul_lt_mul_of_pos_left this (pow_pos hh 2)]
  have h₂ : 4*t^2 ≤ 2*s n - 2*cos (3*theta n) := by
    have hs := (s_bounds hn).1
    have h : 1 ≤ 4*s n*(1+s n) := by nlinarith [sq_nonneg (s n)]
    have ht : 1 - s n = 2*t^2 := half_sq n
    rw [cos_three_mul, ← show s n = cos (theta n) from rfl]
    linarith [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (s_bounds hn).2.le)]
  linarith

end Poly.TwoCenters.Gap
