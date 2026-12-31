module

public import Poly.CommonGapOrient

@[expose] public section

/-! An inward ray at w whose negative points strictly out of the
supporting half-plane at the other end v of a diameter. Its construction
uses reflection in the radial line through v. -/

noncomputable section
namespace Poly.TwoCenters.Gap
open Set Hepta Complex Common
open scoped ComplexConjugate
variable {n : ℕ} {w v b e z a q p u : ℂ} {t : ℝ}

/-- Distance from an end of a diameter to its midpoint. -/
theorem midpoint_dist (hd : dist w v = 2*s n) (ha : a+a = w+v) : dist w a = s n := by
  rw [dist_eq_norm, show w-v = 2*(w-a) by linear_combination ha,
    norm_mul, Complex.norm_ofNat, ← dist_eq_norm] at hd
  linarith

private theorem projection_real (r : ℝ) (x : ℂ) : ((r:ℂ)*x).re = r*x.re := by
  simp [Complex.mul_re]

theorem ray (hn : 3 ≤ n) (ho : Odd n)
    (hw : w ∈ crown n 1) (hv : v ∈ crown n 1) (hd : dist w v = 2*s n) :
    ∃ b e : ℂ, ‖b‖ = 1 ∧ ‖e‖ = 1 ∧ beta n ≤ (e * conj b).re ∧
      (∀ y ∈ frame n 1, (v * conj b).re ≤ (y * conj b).re) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ delta n → w + t*e ∈ frame n 1 := by
  have hv₀ := crown_ne hv ho.pos one_ne_zero
  let g := axis v hv₀
  let b := g w
  have hw' : w ∈ frame n 1 := subset_convexHull ℝ _ hw
  have hb : b ∈ frame n 1 := image_subset_iff.mp (vertex_axis ho.pos hv).subset hw'
  have hne : w ≠ v := dist_pos.mp (hd.symm ▸ mul_pos zero_lt_two (s_pos hn))
  have hbv : dist b v = Metric.diam (frame n 1) := by
    rw [diameter hn ho, ← hd, show dist b v = dist (g w) (g v) by rw [show g v = v from axis_self _]]
    exact g.dist_eq w v
  have hb' := (diam_corners ho.pos hb (subset_convexHull ℝ _ hv) hbv).1
  have hfar : Far n b v := by
    refine ⟨hv, fun x hx => ?_⟩
    rw [← dist_eq_norm, ← dist_eq_norm, dist_comm v b, hbv]
    exact Metric.dist_le_diam_of_mem (frame_bounded ho.pos) (subset_convexHull ℝ _ hx) hb
  let d := dist b w
  let e := (b-w) / (d:ℂ)
  have hd' : 2*beta n ≤ d := side_bound hn ho hb' hw (not_radial ho hv hw hne)
  have hd₀ : 0 < d := by linarith [beta_pos hn]
  have he : (d:ℂ)*e = b-w := mul_div_cancel₀ _ (ofReal_ne_zero.mpr hd₀.ne')
  have hu := crown_unit ho.pos norm_one hb'
  refine ⟨b,e,hu,?_,?_,fun _ hy => hfar.support ho.pos hy,?_⟩
  · rw [show e = (b-w)/(d:ℂ) from rfl, norm_div, ← dist_eq_norm,
      Complex.norm_of_nonneg hd₀.le, div_self hd₀.ne']
  · have h₁ := dist_sq w b
    rw [dist_comm, crown_unit ho.pos norm_one hw, hu] at h₁
    have h₂ : d * (e * conj b).re = 1 - (w * conj b).re := by
      rw [← projection_real, ← mul_assoc, he, sub_mul, mul_conj, sub_re,
        ofReal_re, ← Complex.sq_norm, hu, one_pow]
    apply le_of_mul_le_mul_left _ hd₀
    change d ^ 2 = _ at h₁
    linarith [mul_le_mul_of_nonneg_left hd' hd₀.le]
  · intro r hr hr'
    have hle : r/d ≤ 1 := (div_le_one hd₀).mpr
      (by linarith [delta_beta hn, beta_pos hn])
    have hmem := (convex_convexHull ℝ _).add_smul_sub_mem hw' hb
      (show r/d ∈ Icc (0:ℝ) 1 from ⟨div_nonneg hr hd₀.le, hle⟩)
    rwa [real_smul, ofReal_div, ← he, ← mul_assoc,
      div_mul_cancel₀ _ (ofReal_ne_zero.mpr hd₀.ne')] at hmem

/-- If a pair of points within distance t of the original two positions
is sent close to the two chosen vertices, the rotation is close to one. -/
theorem rotation_bound (hn : 3 ≤ n)
    (hd : dist w v = 2*s n) (ha : a+a = w+v) (hu : ‖u‖ = 1)
    (ht : t ≤ delta n) (hz : dist z w = t) (hq : dist q a ≤ t)
    (h₁ : dist (p+u*z) w ≤ K n*(2*t)) (h₂ : dist (p+u*(q+q-z)) v ≤ K n*(2*t)) :
    ‖u-1‖ ≤ beta n/4 := by
  let D := z - (q+q-z)
  have hx : ‖(w-v)-D‖ ≤ 4*t := by
    have h : (w-v)-D = 2*((w-z)+(q-a)) := by
      unfold D
      linear_combination ha
    rw [h, norm_mul, Complex.norm_ofNat]
    have h' := norm_add_le (w-z) (q-a)
    rw [← dist_eq_norm, ← dist_eq_norm, dist_comm w z] at h'
    linarith
  have hy : ‖u*D-(w-v)‖ ≤ 4*K n*t := by
    rw [show u*D-(w-v) = (p+u*z-w) - (p+u*(q+q-z)-v) by unfold D; ring]
    have h' := norm_sub_le (p+u*z-w) (p+u*(q+q-z)-v)
    rw [dist_eq_norm] at h₁ h₂
    linarith
  have hb := norm_add_le (u*((w-v)-D)) (u*D-(w-v))
  rw [show u*((w-v)-D) + (u*D-(w-v)) = (u-1)*(w-v) by ring, norm_mul,
    ← dist_eq_norm w v, hd, norm_mul, hu, one_mul] at hb
  apply le_of_mul_le_mul_right _ (mul_pos zero_lt_two (s_pos hn))
  linarith [delta_control hn, mul_le_mul_of_nonneg_left ht (K_pos hn).le]

theorem speed_bound (hn : 3 ≤ n)
    (hb : ‖b‖ = 1) (he : ‖e‖ = 1) (hs : beta n ≤ (e*conj b).re)
    (hu : ‖u-1‖ ≤ beta n/4) : beta n/2 ≤ (u*e*conj b).re := by
  have h := re_le_norm (e*conj b - u*e*conj b)
  rw [sub_re, show e*conj b - u*e*conj b = (1-u)*e*conj b by ring, norm_mul,
    norm_mul, norm_sub_rev, he, norm_conj, hb] at h
  linarith [beta_pos hn]

end Poly.TwoCenters.Gap
