module
public import Hepta.SunHalf
public import Hepta.MixBarBuild

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr
variable {M : Hub} {j k : ℕ}

open Petal
open scoped Classical
variable {p : ℂ} (w : Germ M.L p) (g : Iso)

open Gap

open Mix Q42
open Filter hiding pi
open Real (pi)

variable {x y : ℝ}
open Mix.Play


theorem Normal.top_half (a : M.Normal x y) (hc : 0<M.c) : ¬ M.E 112 0 := by
  intro he
  exact a.blocked topHalf_closed (by simp [topHalf]) (by simp [topHalf,Satisfies]) (M.e_upper hc) he

theorem sun_disk {w : ℂ} (hw : w∈M.L.P) (hc : 0<M.c) (hn : ¬M.E 112 0) : ‖w‖<1 := by
  have he : ‖w‖=‖(-I)*(‖w‖:ℂ)‖ := by simp
  obtain ⟨t,ht,hu,hq⟩ := M.revolve hn hw he
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (frame_disk hq) 2
  rw [Complex.sq_norm,normSq_add,← Complex.sq_norm,← Complex.sq_norm,norm_mul,Circle.norm_coe,
    one_mul,← he,Complex.norm_real,Real.norm_eq_abs,sq_abs] at h₁
  have hv : 0≤((tick t:ℂ)*(-I*(‖w‖:ℂ))).re := by
    rw [← mul_assoc,mul_re,ofReal_im,mul_zero,sub_zero,ofReal_re,mul_neg,neg_re,mul_I_re,
      neg_neg,ray_tick,ray_imag]
    norm_num at hu
    exact mul_nonneg (sin_turn (by linarith) (by linarith)).le (norm_nonneg _)
  rw [mul_re,conj_re,ofReal_re,ofReal_im,zero_mul,sub_zero] at h₁
  nlinarith only [h₁,mul_nonneg hc.le hv,sq_pos_of_pos hc]

theorem outside_disk {p : ℂ} (hc : 0<M.c) (hn : ¬M.E 112 0) (hp : ‖p‖=1) (hx : p.re≤0) :
    ¬M.cluster p := by
  intro he
  obtain ⟨z,hz,ha⟩ := M.three_points he
  have hu := sun_disk hz hc hn
  rw [ha] at hu
  have hh := pow_lt_pow_left₀ hu (norm_nonneg _) (by decide : 2≠0)
  rw [Complex.sq_norm,normSq_sub,← Complex.sq_norm,← Complex.sq_norm,hp,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,conj_ofReal,mul_re,ofReal_im,mul_zero,sub_zero,ofReal_re] at hh
  nlinarith only [hh,mul_nonpos_of_nonpos_of_nonneg hx hc.le,sq_nonneg M.c]

theorem Normal.far_side (a : M.Normal x y) (hc : 0<M.c) :
    ¬M.cluster (V 2) ∧ ¬M.cluster (V 3) := by
  constructor
  · exact outside_disk hc (a.top_half hc) (unit_ray _) (by rw [v2,ray_real];linarith [secondCos.2])
  exact outside_disk hc (a.top_half hc) (unit_ray _) (by
    rw [v3,tip_ray,ray_real,show 6/7*pi=pi-1/7*pi by ring,Real.cos_pi_sub];linarith [Mix.flat.1])

end Hepta.Mirror.Hub

