module

public import Poly.CommonGapScale

@[expose] public section

/-! Two enlarged disks. The endpoints of a diameter in the first disk
pin down its centre, forcing a full neighbourhood of one endpoint to
be missed by the second disk. -/

noncomputable section
namespace Poly.TwoCenters.Gap
open Set Hepta Complex Common
open scoped ComplexConjugate
variable {n k : ℕ} {w v a A B : ℂ}

theorem epsilon_le (hn : 3 ≤ n) (k : ℕ) : 9*epsilon n k ≤ scale n k := by
  rw [epsilon_scale]
  have h := (scale_le hn k).trans (delta_le hn)
  nlinarith [scale_pos hn k]

theorem radius (hn : 3 ≤ n) (ho : Odd n) {z q : ℂ} {g : Iso}
    (hz : z ∈ admissible n q g) : dist z q ≤ s n := by
  have h : z ∈ patch n q univ := mem_iUnion₂.mpr ⟨g,mem_univ _,hz⟩
  have h' := patch_radius ho.pos h
  rw [diameter hn ho] at h'
  linarith

private theorem parallelogram (hd : dist w v = 2*s n) (ha : a+a = w+v) (A : ℂ) :
    dist w A ^ 2 + dist v A ^ 2 = 2 * s n ^ 2 + 2 * dist A a ^ 2 := by
  rw [← midpoint_dist hd ha, dist_comm A a]
  simp only [dist_eq_norm, Complex.sq_norm]
  rw [show w-A = (a-A)+(w-a) by ring,
    show v-A = (a-A)-(w-a) by linear_combination -ha, normSq_add, normSq_sub (a-A) (w-a)]
  ring

theorem center_close (hn : 3 ≤ n)
    (hd : dist w v = 2*s n) (ha : a+a = w+v)
    (hw : dist w A ≤ s n + epsilon n k) (hv : dist v A ≤ s n + epsilon n k) :
    dist A a + epsilon n k ≤ scale n k := by
  have h₁ := pow_le_pow_left₀ dist_nonneg hw 2
  have h₂ := pow_le_pow_left₀ dist_nonneg hv 2
  have h₃ := epsilon_pos hn k
  have he := epsilon_le hn k
  have h₄ : epsilon n k ≤ 1 := by linarith [(scale_le hn k).trans (delta_le hn)]
  have h₅ : dist A a ^ 2 ≤ 3*epsilon n k := by
    linarith [parallelogram hd ha A, mul_le_mul_of_nonneg_right (s_bounds hn).2.le h₃.le,
      mul_le_mul_of_nonneg_right h₄ h₃.le]
  have h₆ : dist A a ≤ 2 * scale n k / 3 := by
    rw [← sq_le_sq₀ dist_nonneg (by linarith : 0 ≤ 2*scale n k / 3)]
    linarith [epsilon_scale n k]
  linarith

private theorem distant (hn : 3 ≤ n) (a : ℂ) :
    ∃ x ∈ frame n 1, 1 ≤ dist x a := by
  obtain ⟨x,hx⟩ := exists_far (by omega : 0 < n) a
  refine ⟨x,hx.mem,?_⟩
  rw [← sq_le_sq₀ zero_le_one dist_nonneg, dist_sq, crown_unit (by omega) norm_one hx.vertex]
  linarith [hx.nonpos hn, sq_nonneg ‖a‖]

private theorem separate (hn : 3 ≤ n)
    (hc : frame n 1 ⊆ Metric.closedBall A (s n+epsilon n k) ∪
      Metric.closedBall B (s n+epsilon n k))
    (ha : dist A a + epsilon n k ≤ scale n k) :
    3*(1-s n)/4 ≤ dist B a := by
  obtain ⟨x,hx,hx'⟩ := distant hn a
  have hl := scale_le hn k
  have he := delta_slack hn
  have hε := epsilon_pos hn k
  rcases hc hx with hu | hu
  · rw [Metric.mem_closedBall] at hu
    linarith [dist_triangle x A a, delta_pos hn]
  · rw [Metric.mem_closedBall] at hu
    linarith [dist_triangle x B a, epsilon_le hn k]

theorem outside (hn : 3 ≤ n) (hd : dist w v = 2*s n) (ha : a+a = w+v)
    (hb : 3*(1-s n)/4 ≤ dist B a) :
    s n+2*delta n < dist w B ∨ s n+2*delta n < dist v B := by
  by_contra! h
  have h₀ := delta_pos hn
  have h₁ := pow_le_pow_left₀ dist_nonneg h.1 2
  have h₂ := pow_le_pow_left₀ dist_nonneg h.2 2
  have h₃ := pow_le_pow_left₀ (by linarith [(s_bounds hn).2]) hb 2
  linarith [parallelogram hd ha B, delta_small n,
    mul_le_mul_of_nonneg_right (s_bounds hn).2.le h₀.le,
    mul_le_mul_of_nonneg_right (delta_le hn) h₀.le]

variable {q : Fin k → ℂ} {g : Fin k → Iso}

private theorem impossible_at (hn : 3 ≤ n) (ho : Odd n)
    (hc : ∀ z ∈ frame n 1, ∃ i, z ∈ admissible n (q i) (g i))
    (hq : ∀ i, dist (q i) A ≤ epsilon n k ∨ dist (q i) B ≤ epsilon n k)
    (hw : w ∈ crown n 1) (hv : v ∈ crown n 1) (hd : dist w v = 2*s n)
    (ha : a+a = w+v) (hA : dist A a + epsilon n k ≤ scale n k)
    (hB : s n+2*delta n < dist w B) : False := by
  apply no_ray_cover hn ho hw hv hd ha q g
  intro z hz hzw
  obtain ⟨i,hi⟩ := hc z hz
  refine ⟨i,?_,hi⟩
  rcases hq i with hu | hu
  · linarith [dist_triangle (q i) A a]
  · rw [dist_comm] at hzw
    linarith [radius hn ho hi, dist_triangle4 w z (q i) B,
      epsilon_le hn k, scale_le hn k, epsilon_pos hn k]

private theorem impossible_pair (hn : 3 ≤ n) (ho : Odd n)
    (hc : ∀ z ∈ frame n 1, ∃ i, z ∈ admissible n (q i) (g i))
    (hq : ∀ i, dist (q i) A ≤ epsilon n k ∨ dist (q i) B ≤ epsilon n k)
    (hcov : frame n 1 ⊆ Metric.closedBall A (s n+epsilon n k) ∪
      Metric.closedBall B (s n+epsilon n k))
    (hw : w ∈ crown n 1) (hv : v ∈ crown n 1) (hd : dist w v = 2*s n)
    (hwA : w ∈ Metric.closedBall A (s n+epsilon n k))
    (hvA : v ∈ Metric.closedBall A (s n+epsilon n k)) : False := by
  let a := (w+v)/2
  have ha : a+a = w+v := by unfold a; ring
  have hA := center_close hn hd ha (Metric.mem_closedBall.mp hwA) (Metric.mem_closedBall.mp hvA)
  rcases outside hn hd ha (separate hn hcov hA) with h | h
  · exact impossible_at hn ho hc hq hw hv hd ha hA h
  · exact impossible_at hn ho hc hq hv hw ((dist_comm _ _).trans hd)
      (ha.trans (add_comm w v)) hA h

/-- The quantitative obstruction at the level of admissible pairs.
No common orientation or common target midpoint is assumed here. -/
theorem admissible_gap (hn : 3 ≤ n) (ho : Odd n)
    (hc : ∀ z ∈ frame n 1, ∃ i, z ∈ admissible n (q i) (g i)) (A B : ℂ) :
    ∃ i, epsilon n k < dist (q i) A ∧ epsilon n k < dist (q i) B := by
  by_contra! h
  have hq (i) : dist (q i) A ≤ epsilon n k ∨ dist (q i) B ≤ epsilon n k :=
    or_iff_not_imp_left.mpr fun h' => h i (lt_of_not_ge h')
  have hcov : frame n 1 ⊆ Metric.closedBall A (s n+epsilon n k) ∪
      Metric.closedBall B (s n+epsilon n k) := by
    intro z hz
    obtain ⟨i,hi⟩ := hc z hz
    have hr := radius hn ho hi
    rcases hq i with ha | hb
    · exact .inl (Metric.mem_closedBall.mpr ((dist_triangle z (q i) A).trans (add_le_add hr ha)))
    · exact .inr (Metric.mem_closedBall.mpr ((dist_triangle z (q i) B).trans (add_le_add hr hb)))
  obtain ⟨w,hw,v,hv,hd,hpair⟩ := diameter_pair ho hcov
  rw [diameter hn ho] at hd
  rcases hpair with h | h
  · exact impossible_pair hn ho hc hq hcov hw hv hd h.1 h.2
  · rw [union_comm] at hcov
    exact impossible_pair hn ho hc (fun i => (hq i).symm) hcov hw hv hd h.1 h.2

end Poly.TwoCenters.Gap
