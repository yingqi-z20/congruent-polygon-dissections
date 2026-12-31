module

public import Poly.Basic

@[expose] public section

/-! One-sided angular tests for polygonal regions. The finite hull hypothesis
ensures that a supporting ray cannot disappear at a limit of directions.
No disjointness of the convex components of the region is required. -/

noncomputable section
namespace Poly.TipCone
open Hepta Set Complex Filter Topology

variable {C P : Set ℂ} {z d e : ℂ}

/-- In coordinates relative to z, if no point lies on the positive
horizontal ray, the positive-height part of a finite convex hull has a
uniform upper bound on its horizontal-to-vertical ratio. -/
private theorem slope_bound (hc : Cell C) (X Y : ℂ →ₗ[ℝ] ℝ)
    (hz : ∀ v ∈ C, Y (v-z) = 0 → X (v-z) ≤ 0) :
    ∃ K : ℝ, ∀ v ∈ C, 0 < Y (v-z) → X (v-z) ≤ K * Y (v-z) := by
  obtain ⟨V,hV,eC⟩ := hc.finite
  have hs : V ⊆ C := eC ▸ subset_convexHull ℝ V
  let U := {v ∈ V | 0 < Y (v-z)}
  by_cases hu : U.Nonempty
  case neg =>
    have hV' : V ⊆ {w | Y w ≤ Y z} := by
      intro w hw
      exact le_of_not_gt fun h => hu ⟨w,hw,by rw [map_sub]; exact sub_pos.mpr h⟩
    have hC : C ⊆ {w | Y w ≤ Y z} := eC ▸ convexHull_min hV' (convex_halfSpace_le Y.isLinear _)
    refine ⟨0,fun v hv h => ?_⟩
    rw [map_sub] at h
    exact ((hC hv).not_gt (sub_pos.mp h)).elim
  obtain ⟨p,⟨hp,hp'⟩,hm⟩ := exists_max_image U (fun w => X (w-z) / Y (w-z)) (hV.sep _) hu
  let K := X (p-z) / Y (p-z)
  let L := X - K • Y
  have hL (w : ℂ) : L w = X w - K * Y w := rfl
  have hL₀ : L (p-z) = 0 := by
    rw [hL,show K * Y (p-z) = X (p-z) from div_mul_cancel₀ _ hp'.ne',sub_self]
  have hV' : V ⊆ {w | L w ≤ L z} := by
    intro w hw
    change L w ≤ L z
    rw [← sub_nonpos,← map_sub]
    rcases lt_trichotomy (Y (w-z)) 0 with hw'|hw'|hw'
    · -- Mix w with the maximizing vertex to reach height zero.
      let u := Y (p-z) - Y (w-z)
      have hu' : 0 < u := sub_pos.mpr (hw'.trans hp')
      let a := -Y (w-z) / u
      let b := Y (p-z) / u
      have ha : 0 < a := div_pos (neg_pos.mpr hw') hu'
      have hb : 0 < b := div_pos hp' hu'
      have hab : a+b = 1 := by
        rw [show a+b = u/u by unfold a b u; rw [← add_div,neg_add_eq_sub]]
        exact div_self hu'.ne'
      have he : a • p + b • w - z = a • (p-z) + b • (w-z) := by
        rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul]
      have hY : Y (a • p + b • w - z) = 0 := by
        rw [he,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
        unfold a b
        ring
      have hX := hz _ (hc.body.convex (hs hp) (hs hw) ha.le hb.le hab) hY
      have hL' : L (a • p + b • w - z) ≤ 0 := by rw [hL,hY,mul_zero,sub_zero]; exact hX
      rw [he,map_add,map_smul,map_smul,hL₀,smul_zero,zero_add,smul_eq_mul] at hL'
      exact nonpos_of_mul_nonpos_right hL' hb
    · rw [hL,hw',mul_zero,sub_zero]
      exact hz _ (hs hw) hw'
    · rw [hL,sub_nonpos]
      exact (div_le_iff₀ hw').mp (hm w ⟨hw,hw'⟩)
  have hC : C ⊆ {w | L w ≤ L z} := eC ▸ convexHull_min hV' (convex_halfSpace_le L.isLinear _)
  refine ⟨K, fun v hv _ => ?_⟩
  rw [← sub_nonpos,← hL,map_sub,sub_nonpos]
  exact hC hv

/-- Coordinates in an arbitrary transverse basis d,e. -/
private def transverse (d e : ℂ) : ℂ →ₗ[ℝ] ℝ := (height d e)⁻¹ • height d
private def axial (d e : ℂ) : ℂ →ₗ[ℝ] ℝ := along d - along d e • transverse d e

private theorem transverse_pos (w : ℂ) :
    0 < transverse d e w ↔ 0 < (w/d).im * (e/d).im := by
  change 0 < (height d e)⁻¹ * height d w ↔ 0 < height d w * height d e
  rw [mul_comm,← div_eq_mul_inv,div_pos_iff,mul_pos_iff]

private theorem transverse_dir (d e : ℂ) : transverse d e d = 0 := by
  simp [transverse]

private theorem axial_dir (hd : d ≠ 0) (e : ℂ) : axial d e d = 1 := by
  simp [axial, along_self hd, transverse_dir]

private theorem resolved (hd : d ≠ 0) (he : (e/d).im ≠ 0) (w : ℂ) :
    axial d e w • d + transverse d e w • e = w := by
  have h : height d (w - transverse d e w • e) = height d 0 := by
    rw [map_sub,map_smul,map_zero,smul_eq_mul]
    change height d w - ((height d e)⁻¹ * height d w) * height d e = 0
    rw [mul_comm ((height d e)⁻¹),inv_mul_cancel_right₀ (show height d e ≠ 0 from he),sub_self]
  obtain ⟨a,ha⟩ := (height_eq hd).mp h
  rw [zero_add] at ha
  have ha' := congrArg (along d) ha
  rw [map_sub,map_smul,map_smul,along_self hd,smul_eq_mul,smul_eq_mul,mul_one,mul_comm] at ha'
  have hax : axial d e w = a := ha'
  rw [hax,← ha,sub_add_cancel]

private theorem ray_to_touch (hc : Body C) (hz : z ∈ C) {w : ℂ} (hw : w ≠ 0)
    {a : ℝ} (ha : 0 < a) (h : z + a • w ∈ interior C) : Touch C z w (w*I) := by
  refine (touch_iff hc (left_ne hw)).mpr ⟨⟨hz,a,ha,interior_subset h⟩,(left_side hw).mpr ?_⟩
  have hs := (tend_line (z+a • w) (w*I)).eventually (isOpen_interior.eventually_mem h)
  obtain ⟨b,hb,hm⟩ := (eventually_mem_nhdsWithin.and hs).exists
  refine ⟨_,interior_subset hm,?_⟩
  have hi : height w (w*I) = 1 := by
    change (w*I/w).im = 1
    rw [mul_comm,mul_div_cancel_right₀ _ hw,I_im]
  rw [map_add,height_line,map_smul,hi,smul_eq_mul,mul_one]
  exact lt_add_of_pos_right _ hb

/-- Directions in the sector picked out by a transverse probe really do
meet the interior. The radial coefficient is fixed before the transverse
one, in accordance with the definition of probe. -/
private theorem inside (hc : Cell C) (hd : d ≠ 0) (he : (e/d).im ≠ 0)
    (ht : Touch C z d e) :
    ∀ᶠ w in 𝓝 d, 0 < transverse d e w → Touch C z w (w*I) := by
  have hr := ht.ray hc.body.closed
  have hs := sector_inside hc.body hr (ht.side he)
  obtain ⟨a,ha,hb⟩ := (eventually_mem_nhdsWithin.and (eventually_bind.mp hs)).exists
  change 0 < a at ha
  have h : ∀ᶠ b : ℝ in 𝓝[>] 0, z + a • d + b • e ∈ interior C := eventually_map.mp hb
  obtain ⟨ε,hε,heps⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  change 0 < ε at hε
  have hx : ∀ᶠ w in 𝓝 d, 0 < axial d e w :=
    (isOpen_lt (f := fun _ : ℂ => (0:ℝ)) continuous_const
      (axial d e).continuous_of_finiteDimensional).eventually_mem (x := d)
      (by change 0 < axial d e d; rw [axial_dir hd]; exact zero_lt_one)
  have hy : ∀ᶠ w in 𝓝 d, a * transverse d e w < ε * axial d e w :=
    (isOpen_lt (f := fun w => a * transverse d e w) (g := fun w => ε * axial d e w)
      (continuous_const.mul (transverse d e).continuous_of_finiteDimensional)
      (continuous_const.mul (axial d e).continuous_of_finiteDimensional)).eventually_mem (x := d)
      (by change a * transverse d e d < ε * axial d e d
          rw [transverse_dir,axial_dir hd,mul_zero,mul_one]; exact hε)
  filter_upwards [hx,hy,eventually_ne_nhds hd] with w hw hyw hne
  intro hpos
  have ha' : 0 < a / axial d e w := div_pos ha hw
  apply ray_to_touch hc.body hr.1 hne ha'
  have h' : a / axial d e w * transverse d e w < ε := by
    rw [div_mul_eq_mul_div]
    exact (div_lt_iff₀ hw).mpr hyw
  have h'' : z + a • d + (a / axial d e w * transverse d e w) • e ∈ interior C :=
    heps ⟨mul_pos ha' hpos,h'⟩
  have hw' := congrArg (fun v => (a / axial d e w) • v) (resolved hd he w)
  rw [smul_add,smul_smul,smul_smul,div_mul_cancel₀ _ hw.ne'] at hw'
  rwa [← hw',← add_assoc]

private theorem outside (hc : Cell C) (hd : d ≠ 0) (he : (e/d).im ≠ 0)
    (ht : ¬Touch C z d e) :
    ∀ᶠ w in 𝓝 d, 0 < transverse d e w → ¬Touch C z w (w*I) := by
  by_cases hz : z ∈ C
  case neg => exact Eventually.of_forall fun _ _ h => hz (h.ray hc.body.closed).1
  by_cases hs : Side C z d e
  case neg =>
    refine Eventually.of_forall fun w hw h => ?_
    obtain ⟨_,a,ha,hz⟩ := h.ray hc.body.closed
    apply hs
    refine ⟨_,hz,(transverse_pos _).mp ?_⟩
    rw [add_sub_cancel_left,map_smul,smul_eq_mul]
    exact mul_pos ha hw
  have hnr : ¬Ray C z d := fun hr => ht ((touch_iff hc.body he).mpr ⟨hr,hs⟩)
  have haxis (v) (hv : v ∈ C) (h : transverse d e (v-z) = 0) : axial d e (v-z) ≤ 0 := by
    apply le_of_not_gt
    intro ha
    apply hnr
    refine ⟨hz,_,ha,?_⟩
    have hx := resolved hd he (v-z)
    rw [h,zero_smul,add_zero] at hx
    rw [hx,add_sub_cancel]
    exact hv
  obtain ⟨K,hK⟩ := slope_bound hc _ _ haxis
  have hk : ∀ᶠ w in 𝓝 d, K * transverse d e w < axial d e w :=
    (isOpen_lt (f := fun w => K * transverse d e w)
      (continuous_const.mul (transverse d e).continuous_of_finiteDimensional)
      (axial d e).continuous_of_finiteDimensional).eventually_mem (x := d)
      (by change K * transverse d e d < axial d e d
          rw [transverse_dir,axial_dir hd,mul_zero]; exact zero_lt_one)
  filter_upwards [hk] with w hw
  intro hpos h
  obtain ⟨_,a,ha,hz⟩ := h.ray hc.body.closed
  have hle := hK _ hz
  rw [add_sub_cancel_left,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_left_comm K] at hle
  exact (not_lt_of_ge (hle (mul_pos ha hpos))) (mul_lt_mul_of_pos_left hw ha)

/-- Near d, looking from the side selected by e always gives the same
value as probing that side of d, including for overlapping components. -/
theorem locally (hp : Region P) (z : ℂ) (hd : d ≠ 0) (he : (e/d).im ≠ 0) :
    ∀ᶠ w in 𝓝 d, 0 < (w/d).im * (e/d).im →
      (Touch P z w (w*I) ↔ Touch P z d e) := by
  obtain ⟨K,hK,hc,rfl⟩ := hp
  have hx : ∀ᶠ w in 𝓝 d, ∀ C ∈ K, 0 < transverse d e w →
      (Touch C z w (w*I) ↔ Touch C z d e) := by
    apply (eventually_all_finite hK).mpr
    intro C hC
    by_cases ht : Touch C z d e
    · exact (inside (hc C hC) hd he ht).mono fun _ hw hy => iff_of_true (hw hy) ht
    · exact (outside (hc C hC) hd he ht).mono fun _ hw hy => iff_of_false (hw hy) ht
  filter_upwards [hx] with w hw
  intro hw'
  rw [touch_sUnion hK,touch_sUnion hK]
  have hh := fun C hC => hw C hC ((transverse_pos _).mpr hw')
  constructor
  · rintro ⟨C,hC,h⟩
    exact ⟨C,hC,(hh C hC).mp h⟩
  · rintro ⟨C,hC,h⟩
    exact ⟨C,hC,(hh C hC).mpr h⟩

end Poly.TipCone
