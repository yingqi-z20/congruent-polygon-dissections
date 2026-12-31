module

public import Poly.TriSevenTrig

@[expose] public section

/-! Evaluating the three support coordinates along a radius. -/
noncomputable section
namespace Poly.TriSeven
open Hepta Real
open scoped ComplexConjugate

variable {ρ θ β : ℝ} {u v : ℂ} {n : ℕ}

def point (ρ θ : ℝ) := (ρ : ℂ) * cis θ

theorem point_re (ρ θ : ℝ) : (point ρ θ).re = ρ*cos θ := by
  rw [point,Complex.re_ofReal_mul,cis,Complex.exp_ofReal_mul_I_re]

theorem point_ne (hρ : 0 < ρ) (θ : ℝ) : point ρ θ ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ.ne') (not_zero (cis_norm θ))

theorem point_B (ρ θ : ℝ) : B ω (point ρ θ) = -(ρ*cap θ)/2 := by
  have hw : ω = cis (2*π/3) := by unfold ω root step; norm_num
  rw [B,point,hw,mul_left_comm,← cis_add,Complex.re_ofReal_mul,cis,Complex.exp_ofReal_mul_I_re,
    show 2*π/3+θ = π-(π/3-θ) by ring,cos_pi_sub,cap]
  ring

theorem inv_cis (θ : ℝ) : (cis θ)⁻¹ = cis (-θ) := by
  simp [cis,Complex.exp_neg]

theorem point_C (ρ θ : ℝ) : C ω (point ρ θ) = -(ρ*cap (-θ))/2 := by
  have he : conj (point ρ θ) = point ρ (-θ) := by
    rw [point,map_mul,Complex.conj_ofReal,← Complex.inv_eq_conj (cis_norm θ),inv_cis,point]
  rw [C,← Complex.conj_re,map_mul,omega_third.square.inv,← pow_mul,omega_third.fourth,he]
  exact point_B ρ (-θ)

theorem point_rotate (ρ θ β : ℝ) : cis θ * point ρ β = point ρ (θ+β) := by
  rw [point,mul_left_comm,← cis_add,point]

theorem cap_neg (hβ : 0 ≤ β) (hb : β ≤ π) : cap (-β) ≤ cap β := by
  rw [cap_eq,cap_eq,cos_neg,sin_neg]
  linarith [mul_nonneg (sqrt_nonneg 3) (sin_nonneg_of_nonneg_of_le_pi hβ hb)]

theorem cap_lt (hβ : 0 ≤ β) (ha : β < θ) (hb : θ < 2*π/3-β) : cap β < cap θ := by
  have he := cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg (π/3-θ))
    (show π/3-β ≤ π by linarith [pi_pos]) (abs_lt.mpr ⟨by linarith,by linarith⟩)
  rw [cos_abs] at he
  unfold cap
  linarith

theorem cap_le (hθ : |θ| ≤ π/3) (ht : β ≤ |θ|) (hβ : 0 ≤ β) : cap β ≤ cap |θ| := by
  have he := cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr hθ)
    (show π/3-β ≤ π by linarith [pi_pos]) (by linarith)
  unfold cap
  linarith

theorem cap_point (hz : point ρ θ ∈ T) : ρ*cap |θ| ≤ 1 := by
  obtain ⟨_,hb,hc⟩ := (omega_third.mem _).mp hz
  rw [point_B] at hb
  rw [point_C] at hc
  rcases le_total 0 θ with h|h
  · rw [abs_of_nonneg h]
    linarith
  · rw [abs_of_nonpos h]
    linarith

theorem cube_rot (hu : u^3 = 1) {x : ℂ} (hx : x ∈ T) : u*x ∈ T := by
  by_cases he : u = 1
  · rwa [he,one_mul]
  have hh : Third u := ⟨hu,he⟩
  rw [← rot_T hh]
  exact rotated _ hx

theorem cube_same (hv : v ≠ 0) (he : u^3 = v^3) {x : ℂ} (hx : v*x ∈ T) : u*x ∈ T := by
  have hh : (u/v)^3 = 1 := by rw [div_pow,he,div_self (pow_ne_zero _ hv)]
  simpa only [← mul_assoc,div_mul_cancel₀ _ hv] using cube_rot hh hx

theorem n_step (hn : 0 < n) : (n:ℝ)*step (3*n) = 2*π/3 := by
  unfold step
  push_cast
  have he : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

theorem step_pos (hn : 0 < n) : 0 < step (3*n) := by
  unfold step
  positivity

end Poly.TriSeven
