module

public import Poly.HexGridTriangle
public import Hepta.Support

@[expose] public section

/-! Endpoint jumps on the target hexagon, at any positive real scale. -/

noncomputable section
namespace Poly.HexRigid
open Hepta Set Complex HexPlane

variable {s : ℝ} {z d : ℂ}

theorem hex_body (hs : 0 < s) : Body (H s) :=
  ⟨H_convex _, H_closed _, by rw [H_interior]; exact ⟨0, by simp [hs]⟩⟩

private theorem scale_mem (hs : 0 < s) (z : ℂ) :
    (s:ℂ)*z ∈ H s ↔ z ∈ frame 6 1 := by
  rw [← H_scale hs, ← H_one]
  exact (mul_right_injective₀ (by exact_mod_cast hs.ne' : (s:ℂ) ≠ 0)).mem_set_image

private theorem scale_ray (hs : 0 < s) (z d : ℂ) :
    Ray (H s) ((s:ℂ)*z) d ↔ Ray (frame 6 1) z d := by
  rw [Ray, Ray, scale_mem hs]
  apply and_congr_right
  intro _
  have conv (a : ℝ) : ((s:ℂ)*z + (s*a) • d ∈ H s) ↔ z + a • d ∈ frame 6 1 := by
    rw [← scale_mem hs, mul_add, real_smul, real_smul, ofReal_mul, mul_assoc]
  constructor
  · rintro ⟨a,ha,h⟩
    exact ⟨a/s, div_pos ha hs, (conv (a/s)).mp (by rwa [mul_div_cancel₀ _ hs.ne'])⟩
  · rintro ⟨a,ha,h⟩
    exact ⟨s*a, mul_pos hs ha, (conv a).mpr h⟩

private theorem scale_low (hs : 0 < s) (z d : ℂ) :
    Low (H s) ((s:ℂ)*z) d ↔ Low (frame 6 1) z d := by
  have scale_height (x : ℂ) : height d ((s:ℂ)*x) = s * height d x := by
    rw [← real_smul, map_smul, smul_eq_mul]
  constructor
  · intro h w hw
    have hc := h _ ((scale_mem hs w).mpr hw)
    rwa [scale_height, scale_height, mul_le_mul_iff_right₀ hs] at hc
  · intro h w hw
    obtain ⟨u,rfl⟩ := (Homeomorph.mulLeft₀ (s:ℂ) (by exact_mod_cast hs.ne')).surjective w
    change height d _ ≤ height d ((s:ℂ)*u)
    rw [scale_height, scale_height, mul_le_mul_iff_right₀ hs]
    exact h _ ((scale_mem hs u).mp hw)

private theorem scale_bottom (hs : 0 < s) (z d : ℂ) :
    bottom (H s) ((s:ℂ)*z) d = bottom (frame 6 1) z d := by
  simp only [bottom, scale_ray hs, scale_low hs]

theorem hex_bottom (hs : 0 < s) (hd : ‖d‖ = 1) (z : ℂ) :
    bottom (H s) z d = if d^6 = 1 then
      bit (z = (s:ℂ)*(-ω*d*ω)) - bit (z = (s:ℂ)*(-ω*d)) else 0 := by
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  obtain ⟨v,hv⟩ := (Homeomorph.mulLeft₀ (s:ℂ) hs').surjective z
  change (s:ℂ)*v = z at hv
  subst z
  have norm : ‖-ω*d‖ = 1 := by simp [omega_norm, hd]
  have dir_eq : dir 6 (-ω*d) = d := by
    change -ω*d*(ω-1) = d
    rw [← omega_sq, mul_right_comm, neg_mul, ← pow_succ', omega_cube, neg_neg, one_mul]
  have pow_eq : (-ω*d)^6 = d^6 := by rw [mul_pow, neg_pow, omega_six]; norm_num
  have hb := frame_bottom (by decide : 5 ≤ 6) norm_one norm v
  rw [dir_eq, pow_eq, one_pow] at hb
  simp only [scale_bottom hs, hb, mul_right_inj' hs']

/-- Every nonzero endpoint jump lies at a corner and follows a side. -/
theorem hex_incident (hs : 0 < s) (hd : ‖d‖ = 1) (ht : tip (H s) z d ≠ 0) :
    d^6 = 1 ∧ ∃ w : ℂ, w^6 = 1 ∧ z = (s:ℂ)*w := by
  rw [tip_body (hex_body hs) _ (norm_ne_zero_iff.mp (hd.trans_ne one_ne_zero)),
      hex_bottom hs hd, hex_bottom hs ((norm_neg _).trans hd)] at ht
  have opp : (-d)^6 = d^6 := by rw [neg_pow]; norm_num
  rw [opp] at ht
  by_cases h : d^6 = 1
  · rw [ite_eq_left h, ite_eq_left h] at ht
    refine ⟨h,?_⟩
    by_contra hn
    have hh (w : ℂ) (hw : w^6 = 1) : z ≠ (s:ℂ)*w := fun he => hn ⟨w,hw,he⟩
    have hp : (-ω*d)^6 = 1 := by rw [mul_pow, neg_pow, h, omega_six]; norm_num
    have hq : (-ω*-d)^6 = 1 := by rw [mul_pow, neg_pow, opp, h, omega_six]; norm_num
    rw [bit_false (hh _ (show (-ω*d*ω)^6 = 1 by rw [mul_pow, hp, omega_six, one_mul])),
      bit_false (hh _ hp), bit_false (hh _
        (show (-ω*-d*ω)^6 = 1 by rw [mul_pow, hq, omega_six, one_mul])),
      bit_false (hh _ hq)] at ht
    omega
  · simp [h] at ht

theorem hex_horizontal (hs : 0 < s) (z : ℂ) :
    tip (H s) z 1 =
      bit (z = (s:ℂ)*(1-ω)) - bit (z = (s:ℂ)*(-ω)) +
      (bit (z = (s:ℂ)*(ω-1)) - bit (z = (s:ℂ)*ω)) := by
  rw [tip_body (hex_body hs) z one_ne_zero, hex_bottom hs norm_one,
    hex_bottom hs ((norm_neg _).trans norm_one)]
  have h1 : -ω*ω = 1-ω := by rw [neg_mul, ← sq, omega_sq, neg_sub]
  norm_num [h1, ← sq, omega_sq]

end Poly.HexRigid
