module

public import Poly.FiveCornersIntervals

@[expose] public section

/-! Rigidity at a vertex of a regular odd polygon. If a reflection fixes
the vertex and takes its entire local wedge into the polygon, the two
adjacent edge directions force the reflection to fix the origin. -/

noncomputable section
namespace Poly.FiveCorners
open Set Hepta Complex Filter TwoCenters.Gap
open scoped ComplexConjugate Topology
variable {n : ℕ} {k : ℤ} {t : ℝ} {v b : ℂ}

theorem cis_distance (x y : ℝ) :
    dist (cis x) (cis y) = 2 * |Real.sin ((x-y)/2)| := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), dist_sq, cis_norm, cis_norm, ← cis_neg',
    ← cis_add, ← sub_eq_add_neg, cis, exp_ofReal_mul_I_re, mul_pow,sq_abs]
  have h := Real.cos_two_mul ((x-y)/2)
  rw [mul_div_cancel₀ _ two_ne_zero] at h
  linarith [Real.sin_sq_add_cos_sq ((x-y)/2)]

private theorem side_len (hn : 3 ≤ n) : dist (root n) 1 = 2*beta n := by
  rw [root,← show cis 0 = 1 by simp [cis], cis_distance, sub_zero,
    show step n/2 = alpha n by unfold step alpha theta; ring,
    abs_of_pos (show 0 < Real.sin (alpha n) from beta_pos hn)]
  rfl

private theorem reflect_line (v b : ℂ) (r : ℝ) :
    reflect t k (v + r • (b-v)) =
      reflect t k v + r • (reflect t k b - reflect t k v) := by
  simp only [reflect,spin,real_smul,map_add,map_mul,map_sub,conj_ofReal]
  ring

private theorem local_side (hn : 3 ≤ n) (ho : Odd n) (hv : v ∈ crown n 1)
    (hb : b ∈ crown n 1) (hd : dist b v = 2*beta n)
    (he : reflect t k v = v)
    (hl : ∀ᶠ z in 𝓝 v, z ∈ frame n 1 → reflect t k z ∈ frame n 1) :
    dist b (reflect t k 0) ≤ 1 := by
  have hr₁ : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), r < 1 := nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨r,hr,hr',h⟩ := (eventually_mem_nhdsWithin.and
    (hr₁.and ((tend_line v (b-v)).eventually hl))).exists
  change 0 < r at hr
  have hx := h ((convex_convexHull ℝ _).add_smul_sub_mem (subset_convexHull ℝ _ hv)
    (subset_convexHull ℝ _ hb) (show r ∈ Icc (0:ℝ) 1 from ⟨hr.le,hr'.le⟩))
  rw [reflect_line, he] at hx
  have hdist : dist (reflect t k b) v = 2*beta n := by
    calc
      _ = dist (reflect t k b) (reflect t k v) := by rw [he]
      _ = _ := (reflect_dist _ _ _ _).trans hd
  have hm := cone hn ho hv hx
  have hu := crown_unit ho.pos norm_one hv
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le,
    ← dist_eq_norm, hdist, real_smul, add_mul, mul_conj, add_re, ofReal_re,
    ← Complex.sq_norm, hu, mul_assoc, mul_re, ofReal_re,ofReal_im,
    sub_mul, sub_re, mul_conj, ofReal_re, ← Complex.sq_norm, hu] at hm
  have hproj : beta n*(2*beta n) ≤ 1 - (reflect t k b * conj v).re := by
    apply le_of_mul_le_mul_left _ hr
    linarith
  have hs := dist_sq (reflect t k b) v
  rw [hdist,hu] at hs
  rw [← reflect_dist t k, reflect_twice, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) zero_le_one]
  linarith

/-- The two adjacent vertices cannot both lie in the unit disk centred
at a nonzero point c if the given vertex is on its boundary. -/
private theorem adjacent (hn : 3 ≤ n) (ho : Odd n) (hv : v ∈ crown n 1) {c : ℂ}
    (h₀ : dist v c = 1)
    (h₁ : dist (v*root n) c ≤ 1) (h₂ : dist (v*conj (root n)) c ≤ 1) : c = 0 := by
  have hu := crown_unit ho.pos norm_one hv
  have hr : ‖root n‖ = 1 := cis_norm _
  have e₀ := dist_sq v c
  rw [hu,h₀] at e₀
  have e₁ := pow_le_pow_left₀ dist_nonneg h₁ 2
  have e₂ := pow_le_pow_left₀ dist_nonneg h₂ 2
  rw [dist_sq,norm_mul,hu,hr] at e₁
  rw [dist_sq,norm_mul,hu,norm_conj,hr] at e₂
  have e : (v * root n * conj c).re + (v * conj (root n) * conj c).re =
      2*(root n).re*(v*conj c).re := by
    simp only [mul_re, mul_im, conj_re, conj_im]
    ring
  by_contra h
  have hp : 0 < (v*conj c).re := by linarith [sq_pos_of_pos (norm_pos_iff.mpr h)]
  linarith [mul_lt_mul_of_pos_right (sec_root_re_bounds hn).2 hp]

theorem local_origin (hn : 3 ≤ n) (ho : Odd n) (hv : v ∈ crown n 1)
    (he : reflect t k v = v)
    (hl : ∀ᶠ z in 𝓝 v, z ∈ frame n 1 → reflect t k z ∈ frame n 1) :
    reflect t k 0 = 0 := by
  have hu := crown_unit ho.pos norm_one hv
  have ha : v * conj (root n) ∈ crown n 1 := by
    change (v * conj (root n))^n = 1^n
    rw [mul_pow, ← map_pow, (root_primitive ho.pos).pow_eq_one, map_one, mul_one]
    exact hv
  apply adjacent hn ho hv
  · calc
      _ = dist (reflect t k v) (reflect t k 0) := by rw [he]
      _ = 1 := by rw [reflect_dist, dist_zero_right, hu]
  · apply local_side hn ho hv (next_mem hv ho.pos) _ he hl
    rw [dist_eq_norm, ← mul_sub_one, norm_mul, hu, one_mul, ← dist_eq_norm, side_len hn]
  · apply local_side hn ho hv ha _ he hl
    rw [dist_eq_norm, ← mul_sub_one, norm_mul, hu, one_mul, ← dist_eq_norm,
      ← dist_conj_conj, conj_conj, map_one, side_len hn]

end Poly.FiveCorners
