module

public import Poly.CommonGapRay

@[expose] public section

/-! A single admissible placement cannot cover two sufficiently different
scales along the distinguished ray. For k placements we use k+1 scales. -/

noncomputable section
namespace Poly.TwoCenters.Gap
open Set Hepta Complex
open scoped ComplexConjugate
variable {n k : ℕ} {w v b e a q p u : ℂ} {t r : ℝ}

theorem scale_pos (hn : 3 ≤ n) (k : ℕ) : 0 < scale n k :=
  div_pos (delta_pos hn) (pow_pos (R_pos hn) k)

theorem scale_anti (hn : 3 ≤ n) : Antitone (scale n) := by
  intro i j hij
  exact div_le_div_of_nonneg_left (delta_pos hn).le (pow_pos (R_pos hn) _)
    (pow_le_pow_right₀ (R_bound hn).le hij)

theorem scale_le (hn : 3 ≤ n) (k : ℕ) : scale n k ≤ delta n := by
  simpa [scale] using scale_anti hn (Nat.zero_le k)

theorem scale_step (hn : 3 ≤ n) {i j : ℕ} (h : i < j) :
    R n * scale n j ≤ scale n i := by
  have hR := R_pos hn
  calc
    _ ≤ R n * scale n (i+1) := mul_le_mul_of_nonneg_left (scale_anti hn h) hR.le
    _ = scale n i := by
      unfold scale
      rw [pow_succ]
      field_simp

theorem epsilon_scale (n k : ℕ) : 9*epsilon n k = scale n k ^ 2 := by
  rw [epsilon, scale, div_pow, mul_comm 2 k, pow_mul]
  ring

private theorem travel (hn : 3 ≤ n)
    (ht : 0 < t) (hr : R n * t ≤ r)
    (hb : ‖b‖ = 1) (hs : beta n/2 ≤ (u * e * conj b).re)
    (hy : dist (p + u*(q+q-(w+t*e))) v ≤ K n*(2*t))
    (hy' : (v*conj b).re ≤ ((p + u*(q+q-(w+r*e)))*conj b).re) : False := by
  let Y (l : ℝ) := p + u*(q+q-(w+l*e))
  have hv : (Y t * conj b).re - (v * conj b).re ≤ K n*(2*t) := by
    rw [← sub_re, ← sub_mul]
    refine (re_le_norm _).trans ?_
    rwa [norm_mul, norm_conj, hb, mul_one, ← dist_eq_norm]
  have he : (Y t * conj b).re - (Y r * conj b).re =
      (r-t) * (u*e*conj b).re := by
    rw [← sub_re, show Y t * conj b - Y r * conj b = ((r-t:ℝ):ℂ)*(u*e*conj b) by
      unfold Y
      push_cast
      ring]
    simp [Complex.mul_re]
  have htr : 0 ≤ r-t := by linarith [mul_lt_mul_of_pos_right (R_bound hn) ht]
  have hu : (r-t)*(beta n/2) ≤ K n*(2*t) := by
    change (v*conj b).re ≤ (Y r*conj b).re at hy'
    linarith [mul_le_mul_of_nonneg_left hs htr]
  have hR : R n * beta n = 6*(K n+1) := div_mul_cancel₀ _ (beta_pos hn).ne'
  have h₁ := mul_le_mul_of_nonneg_right hr (beta_pos hn).le
  have h₂ := mul_le_mul_of_nonneg_right (beta_le n) ht.le
  linarith [congrArg (· * t) hR, mul_pos (K_pos hn) ht]

theorem ray_dist (he : ‖e‖ = 1) (ht : 0 ≤ t) : dist (w+t*e) w = t := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_mul, he, mul_one, Complex.norm_of_nonneg ht]

private theorem no_two_scales (hn : 3 ≤ n) (ho : Odd n)
    (hw : w ∈ crown n 1) (hv : v ∈ crown n 1) (hd : dist w v = 2*s n)
    (ha : a+a = w+v) (ht : 0 < t) (ht' : t ≤ delta n) (hr : R n * t ≤ r)
    (hb : ‖b‖ = 1) (he : ‖e‖ = 1) (hs : beta n ≤ (e*conj b).re)
    (hv' : ∀ y ∈ frame n 1, (v*conj b).re ≤ (y*conj b).re)
    (hq : dist q a ≤ t) {g : Iso}
    (hx : w+t*e ∈ admissible n q g) (hy : w+r*e ∈ admissible n q g) : False := by
  have hz : dist (w+t*e) w = t := ray_dist he ht.le
  have hl : s n - 2*t ≤ dist (w+t*e) q := by
    have h := dist_triangle4 w (w+t*e) q a
    rw [midpoint_dist hd ha, dist_comm w (w+t*e), hz] at h
    linarith
  obtain ⟨p,u,hu,h₁,h₂,h₃⟩ := normalize hn ho hw hv hd (by positivity : 0 ≤ 2*t)
    (by linarith) hl hx hy
  have hu' := rotation_bound hn hd ha hu ht' hz hq h₁ h₂
  exact travel hn ht hr hb (speed_bound hn hb he hs hu') h₂ (hv' _ h₃)

/-- The portion of the polygon at distance at most δ from this end of
a diameter cannot be covered by placements whose centres are all within
δ/R^k of the midpoint. -/
theorem no_ray_cover (hn : 3 ≤ n) (ho : Odd n)
    (hw : w ∈ crown n 1) (hv : v ∈ crown n 1) (hd : dist w v = 2*s n)
    (ha : a+a = w+v) (q : Fin k → ℂ) (g : Fin k → Iso)
    (hc : ∀ z ∈ frame n 1, dist z w ≤ delta n →
      ∃ i, dist (q i) a ≤ scale n k ∧ z ∈ admissible n (q i) (g i)) : False := by
  obtain ⟨b,e,hb,he,hs,hv',hray⟩ := ray hn ho hw hv hd
  have h (j : Fin (k+1)) : ∃ i, dist (q i) a ≤ scale n k ∧
      w + scale n j.val*e ∈ admissible n (q i) (g i) := by
    have hp := (scale_pos hn j.val).le
    have hl := scale_le hn j.val
    exact hc _ (hray _ hp hl) ((ray_dist he hp).trans_le hl)
  choose f hf using h
  have bad (i j : Fin (k+1)) (hij : i < j) (heq : f i = f j) : False := by
    have hy := (hf i).2
    rw [heq] at hy
    exact no_two_scales hn ho hw hv hd ha (scale_pos hn j.val) (scale_le hn _)
      (scale_step hn hij) hb he hs hv'
      ((hf j).1.trans (scale_anti hn (Nat.le_of_lt_succ j.isLt))) (hf j).2 hy
  obtain ⟨i,j,hij,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  exact (lt_or_gt_of_ne hij).elim (fun hlt => bad i j hlt heq) (fun hlt => bad j i hlt heq.symm)

end Poly.TwoCenters.Gap
