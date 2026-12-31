module

public import Poly.RotationAnglesGeo

@[expose] public section

/-! The frame contributes only its two endpoint labels at a side. -/

noncomputable section
namespace Poly.Rotation
open Set Hepta Complex TriAxis
open scoped Real

variable {n : ℕ} {t x : ℝ} {P : Set ℂ}

theorem horizontal_frame (hn : 5 ≤ n) (x : ℝ) :
    tip (frame n 1) (line n 1 x) (base n) = bit (x=1) - bit (x=0) := by
  have hz : height (base n) 1 < 0 := by
    change (1 / base n).im < 0
    apply swap_div
    rw [div_one,base,dir,one_mul,sub_im,one_im,sub_zero]
    exact root_up hn
  have hh : height (base n) (line n 1 x) = height (base n) 1 := height_line ..
  have hr : height (base n) (1*root n) = height (base n) 1 := by
    rw [← line_one]; exact height_line ..
  have h₁ : line n 1 x ≠ -(1:ℂ) := by
    intro h
    rw [h,map_neg] at hh
    linarith
  have h₂ : line n 1 x ≠ -(1:ℂ)*root n := by
    intro h
    rw [h,neg_mul,map_neg,hr] at hh
    linarith
  have h₀ : line n 1 x = 1 ↔ x=0 := by
    have he := (line_injective hn one_ne_zero).eq_iff (a := x) (b := 0)
    rwa [line_zero] at he
  have h₃ : line n 1 x = 1*root n ↔ x=1 := by
    have he := (line_injective hn one_ne_zero).eq_iff (a := x) (b := 1)
    rwa [line_one] at he
  rw [tip_body (unitBody (by omega)) _ (base_ne hn),base,
    show -dir n 1 = dir n (-1) by simp [dir],frame_bottom hn norm_one norm_one,
    frame_bottom hn norm_one ((norm_neg _).trans norm_one),ite_eq_left rfl,h₃,h₀,
    bit_false h₂,bit_false h₁,sub_self]
  simp

private theorem up_unique (hn : 5 ≤ n) (ht : t ∈ Ioo (0:ℝ) π)
    (he : base n = ray n t ∨ base n = -ray n t) : False := by
  have hh := height_ray hn ht
  rcases he with he | he
  · exact hh.ne (by rw [← he,height_self])
  have ha := congrArg (height (base n)) he
  rw [height_self,map_neg] at ha
  linarith

private theorem parallel (hn : 5 ≤ n) (ht : t ∈ Ioo (0:ℝ) π) (hx : x ∈ Ioo (0:ℝ) π)
    (he : ray n x = ray n t ∨ ray n x = -ray n t) : t=x := by
  rcases he with he | he
  · apply cis_inj ⟨ht.1.le,by linarith [ht.1,ht.2]⟩ ⟨hx.1.le,by linarith [hx.1,hx.2]⟩
    exact mul_right_cancel₀ (base_ne hn) he.symm
  have ha := congrArg (height (base n)) he
  rw [map_neg] at ha
  linarith [height_ray hn hx,height_ray hn ht]

theorem frame_ray (hn : 5 ≤ n) (ht : t ∈ Ioo (0:ℝ) π) (x : ℝ)
    (hα : t ≠ step n) (hβ : t ≠ beta n) :
    tip (frame n 1) (line n 1 x) (ray n t) = 0 := by
  by_contra h
  obtain ⟨hz,b,hb⟩ := tip_incident hn norm_one (unitBody (by omega)) (ray_norm n t) h
  have he : line n 1 x = 1 ∨ line n 1 x = 1*root n := by
    by_contra! he
    have hh := crown_high hn one_ne_zero (show (1:ℂ) ∈ crown n 1 from rfl) hz he.1 he.2
    exact hh.ne (height_line _ _ _).symm
  have hn' : 0 < n := by omega
  have hh := beta_bounds hn
  rcases he with he | he
  · rw [he] at hb
    cases b
    · apply hβ
      apply parallel hn ht ⟨beta_pos hn,hh.2.2⟩
      rw [ray_beta]
      rwa [back_dir hn',dir_mul n (1 * (root n)⁻¹),one_mul,mul_comm] at hb
    rw [out_true] at hb
    exact up_unique hn ht hb
  rw [he] at hb
  cases b
  · rw [back_dir hn',mul_inv_cancel_right₀ (sec_root_ne n)] at hb
    apply up_unique hn ht
    rcases hb with hb | hb
    · exact .inr (neg_eq_iff_eq_neg.mp hb)
    exact .inl (neg_injective hb)
  apply hα
  apply parallel hn ht ⟨hh.1,hh.2.1.trans hh.2.2⟩
  rw [ray_step,base,← out_true,adj_out]
  exact hb

theorem rays_frame (hn : 5 ≤ n) (x t : ℝ) :
    rays (frame n 1) (line n 1 x) (base n) t =
      bit (x=0)*bit (t=beta n) - bit (x=1)*bit (t=step n) := by
  have hh := beta_bounds hn
  by_cases ha : t = step n
  · subst t
    rw [rays,ite_eq_left (show step n ∈ Ioo (0:ℝ) π from ⟨hh.1,hh.2.1.trans hh.2.2⟩),
      ← ray,ray_step,base,outer_true hn,bit_false hh.2.1.ne,bit_true rfl,mul_zero,mul_one,zero_sub]
  by_cases hb : t = beta n
  · subst t
    rw [rays,ite_eq_left (show beta n ∈ Ioo (0:ℝ) π from ⟨beta_pos hn,hh.2.2⟩),
      ← ray,ray_beta,tip_neg,base,outer hn (show (1:ℂ) ∈ crown n 1 from rfl),
      bit_false ha,bit_true rfl,mul_zero,mul_one,sub_zero]
    rfl
  rw [bit_false ha,bit_false hb,mul_zero,mul_zero,sub_zero,rays]
  split
  · next ht => exact frame_ray hn ht x ha hb
  rfl

theorem half_frame (hn : 5 ≤ n) (t : ℝ) :
    half (frame n 1) 1 (base n) t = bit (t=beta n) - bit (t=0) := by
  by_cases h : t = 0
  · subst t
    rw [half,ite_eq_left (show (0:ℝ) ∈ Ico (0:ℝ) π from ⟨le_rfl,Real.pi_pos⟩),
      cis_zero,one_mul,← line_zero n 1]
    simpa [bit_false (beta_pos hn).ne] using horizontal_frame hn 0
  have he : half (frame n 1) 1 (base n) t = rays (frame n 1) (line n 1 0) (base n) t := by
    rw [line_zero,half,rays]
    have hh : t ∈ Ico (0:ℝ) π ↔ t ∈ Ioo (0:ℝ) π :=
      and_congr_left' ⟨fun ht => ht.lt_of_ne (Ne.symm h),le_of_lt⟩
    simp only [hh]
  rw [he,rays_frame hn,bit_false h]
  simp

theorem record_rotate (hn : 0 < n) (hs : Symmetric n 0 P) {a : ℂ}
    (ha : a ∈ crown n 1) (z d : ℂ) : record P (a*z) (a*d) = record P z d := by
  have he : rays P (a*z) (a*d) = rays P z d := by
    funext t
    rw [rays,rays,mul_left_comm _ a,tip_rotate hn hs ha]
  rw [record,record,he,tip_rotate hn hs ha]

theorem coeff_bit (s t : ℝ) : (Y s).coeff t = (bit (t=s) : ℝ) := by
  rw [coeff_Y]
  by_cases h : t=s
  · rw [ite_eq_left h,bit_true h,Int.cast_one]
  rw [ite_eq_right h,bit_false h,Int.cast_zero]

theorem record_frame (hn : 5 ≤ n) {a : ℂ} (ha : a ∈ crown n 1) (x : ℝ) :
    record (frame n 1) (line n a x) (dir n a) =
      target (Y (beta n), (1:ℤ)) (Y (step n),1) x := by
  have hn' : 0 < n := by omega
  rw [line_mul n a,dir_mul n a,record_rotate hn' (frame_symmetric hn') ha,← base,record,
    horizontal_frame hn]
  have hr := rays_finite (unitRegion (by omega : 3 ≤ n)) (base_ne hn) (line n 1 x)
  apply Prod.ext
  · apply series_ext
    intro t
    simp only [series_coeff hr,rays_frame hn]
    by_cases h₀ : x=0
    · subst x; simp [target,coeff_bit]
    by_cases h₁ : x=1
    · subst x; simp [target,coeff_bit]
    simp [target,h₀,h₁ ]
  by_cases h₀ : x=0
  · subst x; simp [target]
  by_cases h₁ : x=1
  · subst x; simp [target]
  simp [target,h₀,h₁ ]

end Poly.Rotation
