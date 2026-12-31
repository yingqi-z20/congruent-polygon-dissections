module

public import Poly.SignedRouteBase

@[expose] public section

/-! Uniform inner discs for the two regular polygons in §1 of
`families/环面流.md`. The elementary lower bound (1+cos(2π/n))/2
for the inradius suffices. The sector criterion follows `Poly.Sector`,
with the two supporting projections bounded directly by the norm. -/

noncomputable section
namespace Poly.Signed.Flow.Graph
open Set Hepta Complex Filter Topology
variable {n : ℕ} {ε : ℝ}

private theorem sec_of_bound (hn : 3 ≤ n) (i : Fin n) {z : ℂ} (hz : ‖z‖ + ‖z‖ ≤ 1 + (root n).re)
    (hm : ∀ q ∈ crown n 1, secScore n q z ≤ secScore n (root n ^ i.val) z) :
    z ∈ sec n i := by
  have hn' : 0 < n := by omega
  have hq := sec_vertex hn' i.val
  have hq' := pow_ne_zero i.val (sec_root_ne n)
  have hr := sec_root_im_pos hn
  have h₁ := sub_nonpos.mpr (hm _ (next_mem hq hn'))
  have hd := secScore_diff n (root n ^ i.val * root n) z
  rw [mul_div_cancel_right₀ _ (sec_root_ne n)] at hd
  rw [hd] at h₁
  have hr' : root n ∈ crown n 1 := (root_primitive hn').pow_eq_one.trans (one_pow _).symm
  have h₂ := sub_nonneg.mpr (hm _ (crown_div one_ne_zero hq hr'))
  rw [secScore_diff] at h₂
  have h₃ : secScore n (root n ^ i.val) z ≤ 1 + (root n).re := by
    rw [secScore_apply]
    refine le_trans (add_le_add (re_le_norm _) (re_le_norm _)) ?_
    simp only [norm_div,norm_mul,norm_pow,root,cis_norm,one_pow,one_mul,div_one]
    exact hz
  obtain ⟨p,rfl⟩ := (secEquiv hn i).surjective z
  rw [secEquiv_mem_sec]
  refine ⟨?_, ?_, ?_⟩
  · rw [secEquiv_apply, mul_div_mul_left _ _ hq', add_div,
      mul_div_cancel_right₀ _ (sec_root_ne n), div_eq_mul_inv,
      inv_eq_conj (show ‖root n‖ = 1 from cis_norm _), add_im, ofReal_im, add_zero,
      mul_im, ofReal_re, conj_im, ofReal_im, zero_mul, add_zero] at h₁
    exact nonneg_of_mul_nonpos_left
      (nonpos_of_mul_nonpos_right (nonpos_of_mul_nonpos_left h₁ hr) zero_lt_two) (neg_lt_zero.mpr hr)
  · rw [secEquiv_apply, mul_div_cancel_left₀ _ hq', add_im, ofReal_im, zero_add,
      mul_im, ofReal_re, ofReal_im, zero_mul, add_zero] at h₂
    exact nonneg_of_mul_nonneg_left
      (nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left h₂ hr) zero_lt_two) hr
  · rw [secScore_eval] at h₃
    exact (mul_le_mul_iff_left₀ (by linarith [(sec_root_re_bounds hn).1] :
      0 < 1 + (root n).re)).mp (by simpa only [one_mul] using h₃)

theorem unit_disk (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ‖z‖ ≤ 1-ε → z ∈ frame n 1 := by
  have ht : Tendsto Hepta.step atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun n => (root n).re) atTop (𝓝 1) := by
    simpa only [Function.comp_def,root,cis,exp_ofReal_mul_I_re,Real.cos_zero] using
      (Real.continuous_cos.tendsto 0).comp ht
  filter_upwards [eventually_ge_atTop 3,
    hc.eventually_const_lt (show 1-2*ε < 1 by linarith)] with n hn hb
  intro z hz
  have hn' : 0 < n := by omega
  let : NeZero n := ⟨hn'.ne'⟩
  obtain ⟨q,hq,hm⟩ := exists_max_image (crown n 1) (fun q => secScore n q z)
    (crown_finite hn') ⟨1,rfl⟩
  obtain ⟨j,hj,rfl⟩ := (root_primitive hn').eq_pow_of_pow_eq_one
    (show q^n = 1 from Eq.trans hq (one_pow _))
  exact sec_sub_frame hn ⟨j,hj⟩ (sec_of_bound hn _ (by linarith) hm)

theorem scaled_disk {r : ℝ} (hr : 0 < r) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ‖z‖ ≤ r-ε → z ∈ frame n (r:ℂ) := by
  filter_upwards [unit_disk (div_pos he hr)] with n hn
  intro z hz
  have h : (r:ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  rw [← scale_frame n h]
  refine ⟨z/r,hn _ ?_,mul_div_cancel₀ _ h⟩
  rw [norm_div,norm_real,Real.norm_eq_abs,abs_of_pos hr,div_le_iff₀ hr,
    sub_mul,one_mul,div_mul_cancel₀ _ hr.ne']
  exact hz

theorem disks {p q : ℕ} {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ {n : ℕ}, N ≤ n → (∀ x : ℂ, ‖x‖ ≤ 1-ε → x ∈ frame n 1) ∧
      (∀ x : ℂ, ‖x‖ ≤ radiusRatio p q-ε → x ∈ frame n (radiusRatio p q)) := by
  have h := (unit_disk he).and (scaled_disk (zero_lt_one.trans_le (radius_ge p q)) he)
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  exact ⟨N,fun {_} hn => hN _ hn⟩

end Poly.Signed.Flow.Graph
