module

public import Poly.FiveCornersAngles
public import Poly.Center

@[expose] public section

/-! The closed sets of points satisfying the necessary partner conditions,
and the strict angular bounds for their vertices. Enlarging the unknown
pieces to these closed sets removes any regularity requirement on them. -/

noncomputable section
namespace Poly.FiveCorners
open Set Hepta Complex
open scoped ComplexConjugate Real
variable {n : ℕ} {p x k d : ℤ} {t : ℝ} {z : ℂ}

def fit (n : ℕ) (t : ℝ) (k : ℤ) := spin t k ⁻¹' frame n 1
def core (n : ℕ) (t : ℝ) (d : ℤ) := fit n t d ∩ fit n t (-d)
def arm (n : ℕ) (t : ℝ) (k : ℤ) := fit n t k ∩ fit n t (2*k)
def central (n : ℕ) (t : ℝ) (d : ℤ) := core n t d ∪ arm n t (-d) ∪ arm n t d

theorem fit_closed (hn : 0 < n) (t : ℝ) (k : ℤ) : IsClosed (fit n t k) :=
  ((crown_finite hn).isClosed_convexHull ℝ).preimage
    (show Continuous (spin t k) by unfold spin; fun_prop)

theorem core_closed (hn : 0 < n) (t : ℝ) (d : ℤ) : IsClosed (core n t d) :=
  (fit_closed hn _ _).inter (fit_closed hn _ _)

theorem central_closed (hn : 0 < n) (t : ℝ) (d : ℤ) : IsClosed (central n t d) := by
  have h (k : ℤ) : IsClosed (arm n t k) := (fit_closed hn _ _).inter (fit_closed hn _ _)
  exact ((core_closed hn _ _).union (h _)).union (h _)

theorem frame_conj (hz : z ∈ frame n 1) : conj z ∈ frame n 1 := by
  have h : conj z ∈ Hepta.flip (frame n 1) := mem_image_of_mem _ hz
  rwa [flip_frame] at h

theorem fit_conj (hz : z ∈ fit n t k) : conj z ∈ fit n t (-k) := by
  change spin t (-k) (conj z) ∈ frame n 1
  rw [← spin_conj]
  exact frame_conj hz

theorem core_conj (hz : z ∈ core n t d) : conj z ∈ core n t d := by
  exact ⟨by simpa only [neg_neg] using fit_conj hz.2, fit_conj hz.1⟩

private theorem half_angle_bounds (hk : 0 < k) (hk' : k < 6) :
    0 < (k:ℝ)*π/6 ∧ (k:ℝ)*π/6 < π := by
  have h : 0 < (k:ℝ) := by exact_mod_cast hk
  have h' : (k:ℝ) < 6 := by exact_mod_cast hk'
  exact ⟨by positivity, by linarith [mul_lt_mul_of_pos_right h' Real.pi_pos]⟩

theorem coeff_ne (hk : 0 < k) (hk' : k < 6) : coeff k ≠ 1 := by
  obtain ⟨h,h'⟩ := half_angle_bounds hk hk'
  have hs := Real.sin_pos_of_pos_of_lt_pi h h'
  intro he
  have hc := congrArg Complex.re he
  rw [coeff,cis,exp_ofReal_mul_I_re,one_re,
    show (k:ℝ)*π/3 = 2*((k:ℝ)*π/6) by ring,Real.cos_two_mul] at hc
  linarith [Real.sin_sq_add_cos_sq (k*π/6),sq_pos_of_pos hs]

private theorem turn_drop (hn : 0 < n) (ht : t ≠ 0) (hk : coeff k ≠ 1)
    (hz : ‖z‖ = 1) (hf : z ∈ fit n t k) : 0 < t*(z.re - (coeff k*z).re) := by
  let u := coeff k
  have hu : u * conj u = 1 := by rw [mul_conj,← Complex.sq_norm,coeff_norm]; simp
  have he : spin t k z = u*z - t*(u-1) := by unfold spin u; ring
  have hs := pow_le_pow_left₀ (norm_nonneg _) (frame_norm_le hn hf) 2
  rw [he, Complex.sq_norm,normSq_sub, ← Complex.sq_norm,norm_mul,coeff_norm,hz] at hs
  have e : u*z*conj (t*(u-1)) = t*(z-u*z) := by
    rw [map_mul,conj_ofReal,map_sub,map_one]
    linear_combination (t:ℂ) * z * hu
  rw [e,mul_re,ofReal_re,ofReal_im,sub_re] at hs
  have hp := normSq_pos.mpr (mul_ne_zero (ofReal_ne_zero.mpr ht) (sub_ne_zero.mpr hk))
  change 0 < t*(z.re - (u*z).re)
  linarith

private theorem cos_drop (hn : 0 < n) (ht : 0 < t*sigma p)
    (hk : 0 < k) (hk' : k < 6) (hf : node n p x ∈ fit n t k) :
    Real.cos (x*alpha n + k*π/3) < Real.cos (x*alpha n) := by
  have ht₀ : t ≠ 0 := left_ne_zero_of_mul (ne_of_gt ht)
  have h := turn_drop hn ht₀ (coeff_ne hk hk') (node_norm _ _ _) hf
  rw [node,rot,coeff, show cis (k*π/3) * (sigma p * cis (x*alpha n)) =
      sigma p * cis (x*alpha n + k*π/3) by rw [cis_add]; ring] at h
  simp only [cis, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, exp_ofReal_mul_I_re] at h
  apply lt_of_mul_lt_mul_left _ ht.le
  linarith

private theorem sin_interval {a b : ℝ} (ha : -π ≤ a) (ha' : a ≤ π)
    (hb : 0 < b) (hb' : b < π) (hc : Real.cos (a+2*b) < Real.cos a) :
    0 < a+b ∧ a+b < π := by
  have h := sub_pos.mpr hc
  rw [Real.cos_sub_cos, show (a+(a+2*b))/2 = a+b by ring,
    show (a-(a+2*b))/2 = -b by ring, Real.sin_neg] at h
  have hs : 0 < Real.sin (a+b) := by
    apply lt_of_mul_lt_mul_right _ (Real.sin_pos_of_pos_of_lt_pi hb hb').le
    linarith
  constructor
  · by_contra! he
    exact hs.not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le he (by linarith))
  · by_contra! he
    have h' := Real.sin_nonneg_of_nonneg_of_le_pi
      (show 0 ≤ a+b-π by linarith) (show a+b-π ≤ π by linarith)
    rw [Real.sin_sub_pi] at h'
    linarith

/-- A vertex with its positive k-step partner inside the polygon lies
in the open interval (−kπ/6, π−kπ/6), measured after the sign change. -/
theorem turn_interval (hn : 3 ≤ n) (ht : 0 < t*sigma p)
    (hk : 0 < k) (hk' : k < 6) (hx : -(n:ℤ) ≤ x) (hx' : x ≤ n)
    (hf : node n p x ∈ fit n t k) : -(k*n) < 6*x ∧ 6*x < (6-k)*n := by
  have hα := alpha_pos hn
  have hnα := alpha_mul hn
  have h₁ : -(n:ℝ) ≤ x := by exact_mod_cast hx
  have h₂ : (x:ℝ) ≤ n := by exact_mod_cast hx'
  have hc := cos_drop (by omega : 0 < n) ht hk hk' hf
  rw [show (k:ℝ)*π/3 = 2*((k:ℝ)*π/6) by ring] at hc
  obtain ⟨h,h'⟩ := half_angle_bounds hk hk'
  obtain ⟨hl,hu⟩ := sin_interval
    (by linarith [mul_le_mul_of_nonneg_right h₁ hα.le] : -π ≤ x*alpha n)
    (by linarith [mul_le_mul_of_nonneg_right h₂ hα.le]) h h' hc
  have hkn : (k:ℝ) * (n:ℝ) * alpha n = k*π := by rw [mul_assoc, hnα]
  constructor
  · have : -((k:ℝ)*n) < 6*x := by
      apply lt_of_mul_lt_mul_right _ hα.le
      linarith
    exact_mod_cast this
  · have : 6*(x:ℝ) < (6-k)*n := by
      apply lt_of_mul_lt_mul_right _ hα.le
      linarith
    exact_mod_cast this

theorem back_interval (hn : 3 ≤ n) (ht : 0 < t*sigma p)
    (hk : 0 < k) (hk' : k < 6) (hx : -(n:ℤ) ≤ x) (hx' : x ≤ n)
    (hf : node n p x ∈ fit n t (-k)) : -((6-k)*n) < 6*x ∧ 6*x < k*n := by
  have h := fit_conj hf
  rw [← node_neg, neg_neg] at h
  have := turn_interval hn ht hk hk' (by omega) (by omega) h
  omega

theorem core_interval (hn : 3 ≤ n) (ht : 0 < t*sigma p)
    (hd : d = 1 ∨ d = 2) (hx : -(n:ℤ) ≤ x) (hx' : x ≤ n)
    (hf : node n p x ∈ core n t d) : -(d*n) < 6*x ∧ 6*x < d*n :=
  ⟨(turn_interval hn ht (by omega) (by omega) hx hx' hf.1).1,
   (back_interval hn ht (by omega) (by omega) hx hx' hf.2).2⟩

theorem central_interval (hn : 3 ≤ n) (ht : 0 < t*sigma p)
    (hd : d = 1 ∨ d = 2) (hx : 0 ≤ x) (hx' : x ≤ n)
    (hf : node n p x ∈ central n t d) : 6*x < 6*n - 2*(d*n) := by
  rcases hf with (h|h)|h
  · have := (core_interval hn ht hd (by omega) hx' h).2
    rcases hd with rfl|rfl <;> omega
  · have := (back_interval hn ht (by omega) (by omega) (by omega) hx' h.1).2
    rcases hd with rfl|rfl <;> omega
  · have := (turn_interval hn ht (by omega) (by omega) (by omega) hx' h.2).2
    linarith

end Poly.FiveCorners
