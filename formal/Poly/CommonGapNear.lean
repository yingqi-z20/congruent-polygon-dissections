module

public import Poly.CommonGapChord

@[expose] public section

/-! Stability of longest chords. To avoid choosing angular coordinates,
we first bound the radial deficit by the squared diameter deficit. At a
vertex the side length gives a supporting cone, improving the resulting
square-root distance bound to the needed linear one. -/

noncomputable section
namespace Poly.TwoCenters.Gap
open Set Hepta Complex Common
open scoped ComplexConjugate
variable {n : ℕ} {x y w : ℂ} {r : ℝ}

theorem dist_sq (x y : ℂ) :
    dist x y ^ 2 = ‖x‖^2 + ‖y‖^2 - 2 * (x * conj y).re := by
  rw [dist_eq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, normSq_sub]

theorem cone (hn : 3 ≤ n) (ho : Odd n)
    (hw : w ∈ crown n 1) (hx : x ∈ frame n 1) :
    beta n * dist x w ≤ 1 - (x * conj w).re := by
  let f := reCLM.toLinearMap.comp (LinearMap.mulRight ℝ (conj w))
  let S := {z : ℂ | beta n * ‖z-w‖ ≤ 1 - f z}
  have hsub : crown n 1 ⊆ S := by
    intro z hz
    change beta n * ‖z-w‖ ≤ 1 - (z * conj w).re
    rw [← dist_eq_norm]
    have hd := dist_sq z w
    rw [crown_unit ho.pos norm_one hz, crown_unit ho.pos norm_one hw] at hd
    by_cases he : z = w
    · rw [he, dist_self] at hd ⊢
      linarith
    have h := mul_le_mul_of_nonneg_right (side_bound hn ho hz hw he) (show 0 ≤ dist z w from dist_nonneg)
    linarith
  have hc : Convex ℝ S := by
    intro z hz y hy a b ha hb hab
    change beta n * ‖z-w‖ ≤ 1 - f z at hz
    change beta n * ‖y-w‖ ≤ 1 - f y at hy
    change beta n * ‖a • z + b • y - w‖ ≤ 1 - f (a • z + b • y)
    have he : a • z + b • y - w = a • (z-w) + b • (y-w) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    rw [he, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have ht := norm_add_le (a • (z-w)) (b • (y-w))
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at ht
    linarith [mul_le_mul_of_nonneg_left ht (beta_pos hn).le, mul_le_mul_of_nonneg_left hz ha,
      mul_le_mul_of_nonneg_left hy hb]
  rw [dist_eq_norm]
  exact convexHull_min hsub hc hx

theorem radial_deficit (hn : 3 ≤ n) (ho : Odd n)
    (hx : x ∈ frame n 1) (hy : y ∈ frame n 1) :
    1 - ‖x‖^2 + dist x y ^ 2 ≤ (2*s n)^2 := by
  obtain ⟨w, hw⟩ := exists_far ho.pos y
  have hd := Metric.dist_le_diam_of_mem (frame_bounded ho.pos) hw.mem hy
  rw [diameter hn ho] at hd
  have he := pow_le_pow_left₀ dist_nonneg hd 2
  rw [dist_sq, crown_unit ho.pos norm_one hw.vertex] at he
  rw [dist_sq]
  linarith [hw.support ho.pos hx]

private theorem near_corner (hn : 3 ≤ n) (ho : Odd n)
    (hx : x ∈ frame n 1) (hy : y ∈ frame n 1)
    (hr : 0 ≤ r) (hr' : r ≤ 2*delta n) (hl : 2*s n - 2*r ≤ dist x y) :
    ∃ w ∈ crown n 1, dist x w ≤ K n * r := by
  obtain ⟨w, hw⟩ := exists_far ho.pos (-x)
  have hu := crown_unit ho.pos norm_one hw.vertex
  have hproj := hw.support ho.pos hx
  rw [map_neg, mul_neg, mul_neg, mul_conj, neg_re, neg_re, ofReal_re,
    ← Complex.sq_norm] at hproj
  have he := dist_sq w x
  rw [dist_comm, hu, show (w * conj x).re = (x * conj w).re by
    rw [← conj_re (w * conj x), map_mul, conj_conj, mul_comm]] at he
  rw [show (w * conj x).re = (x * conj w).re by
    rw [← conj_re (w * conj x), map_mul, conj_conj, mul_comm]] at hproj
  have hd : 1 - ‖x‖^2 ≤ 8*s n*r := by
    have h : 0 ≤ 2*s n - 2*r := by linarith [(s_bounds hn).1, delta_slack hn]
    linarith [radial_deficit hn ho hx hy, pow_le_pow_left₀ h hl 2, sq_nonneg r]
  have hsmall : dist x w ≤ 1-s n := by
    rw [← sq_le_sq₀ dist_nonneg (sub_nonneg.mpr (s_bounds hn).2.le)]
    linarith [delta_small n, mul_le_mul_of_nonneg_right (s_bounds hn).2.le hr]
  have hlin : (2*beta n - (1-s n)) * dist x w ≤ 8*s n*r := by
    linarith [cone hn ho hw.vertex hx, mul_le_mul_of_nonneg_right hsmall (show 0 ≤ dist x w from dist_nonneg)]
  have hpos : 0 < 2*beta n - (1-s n) := by
    apply lt_of_mul_lt_mul_right _ (K_pos hn).le
    linarith [gain hn, s_pos hn]
  refine ⟨w, hw.vertex, le_of_mul_le_mul_left ?_ hpos⟩
  linarith [mul_le_mul_of_nonneg_right (gain hn) hr]

/-- A chord of length at least 2s−2r has both endpoints within Kr of
the corresponding endpoints of a diameter, whenever 0 ≤ r ≤ 2δ. -/
theorem near_diameter (hn : 3 ≤ n) (ho : Odd n)
    (hx : x ∈ frame n 1) (hy : y ∈ frame n 1)
    (hr : 0 ≤ r) (hr' : r ≤ 2*delta n) (hl : 2*s n - 2*r ≤ dist x y) :
    ∃ w ∈ crown n 1, ∃ v ∈ crown n 1,
      dist w v = 2*s n ∧ dist x w ≤ K n*r ∧ dist y v ≤ K n*r := by
  obtain ⟨w, hw, hw'⟩ := near_corner hn ho hx hy hr hr' hl
  obtain ⟨v, hv, hv'⟩ := near_corner hn ho hy hx hr hr' (by rwa [dist_comm])
  refine ⟨w, hw, v, hv, long_chord hn ho hw hv ?_, hw', hv'⟩
  rw [dist_comm] at hv'
  linarith [dist_triangle4 x w v y, mul_le_mul_of_nonneg_left hr' (K_pos hn).le]

end Poly.TwoCenters.Gap
