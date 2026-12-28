module
public import Hepta.MixRadial

@[expose] public section
noncomputable section
namespace Hepta.Mix
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42 Gap


theorem direction {v z : ℂ} (he : ‖z‖=‖v‖) : ∃ d : Circle, (d:ℂ)*z=v := by
  by_cases hz : z=0
  · rw [hz,norm_zero] at he
    exact ⟨1,by rw [hz,mul_zero,norm_eq_zero.mp he.symm]⟩
  let d : Circle := ⟨v/z,by
    change _∈Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,norm_div,←he,div_self (norm_ne_zero_iff.mpr hz)]⟩
  exact ⟨d,div_mul_cancel₀ _ hz⟩

theorem disk_proj {w v : ℂ} {c : ℝ} (hw : (c:ℂ)+w ∈ Hepta.frame 7 1)
    (hv : ‖(c:ℂ)+v‖=1) (he : ‖w‖=‖v‖) : c*(w-v).re≤0 := by
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (frame_disk hw) 2
  rw [← hv,add_comm _ w,add_comm _ v,Complex.sq_norm,Complex.sq_norm,normSq_add,normSq_add,
    ← Complex.sq_norm w,← Complex.sq_norm v,he,conj_ofReal,mul_re,mul_re,ofReal_re,ofReal_im] at h₁
  rw [sub_re]
  linarith only [h₁]

theorem disk_sine {p : ℂ} {c t : ℝ} (hp : ‖p‖=1) (ht : 0<t) (hu : t<1)
    (hq : (c:ℂ)+(tick t:ℂ)*(p-c)∈Hepta.frame 7 1) :
    0≤c*(ray t*(p-c)).im := by
  have hh := disk_proj (v:=p-c) hq (by rwa [add_sub_cancel]) (by rw [norm_mul,Circle.norm_coe,one_mul])
  rw [← sub_one_mul,phase,mul_assoc,show ray t*I*(p-c)=I*(ray t*(p-c)) by ring,
    mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,I_mul_re] at hh
  apply nonneg_of_mul_nonneg_left _ (sin_turn ht hu)
  linarith only [hh]

theorem sweep_one {c t : ℝ} (hc : c<0) (ht : 0<t) (hu : t<1)
    (s : ℝ) (hq : (c:ℂ)+(tick t:ℂ)*(ray s-c)∈Hepta.frame 7 1) :
    Real.sin ((s+t)*pi)≤c*Real.sin (t*pi) := by
  have hh := disk_sine (unit_ray s) ht hu hq
  rw [mul_sub,mul_comm (ray t) (ray s),← ray_add,sub_im,mul_im,ofReal_re,ofReal_im,mul_zero,
    zero_add,ray_imag,ray_imag,mul_comm (Real.sin _)] at hh
  exact sub_nonpos.mp (nonpos_of_mul_nonneg_right hh hc)

end Hepta.Mix

namespace Hepta.Mirror.Hub
open Complex Mix Gap
variable (M : Hub)

theorem revolve {F : ℕ} (hn : ¬M.E F 0) {w v : ℂ} (hw : w∈M.L.P) (he : ‖w‖=‖v‖) :
    ∃ t : ℝ, 0<t ∧ t<F/224 ∧ (M.c:ℂ)+(tick t:ℂ)*v ∈ Hepta.frame 7 1 := by
  obtain ⟨d,hd⟩ := direction he
  obtain ⟨t,ht,hu,hq⟩ := M.radial hn hw d
  rw [mul_comm _ (tick t:ℂ),mul_assoc,hd] at hq
  exact ⟨t,ht,hu,hq⟩

theorem orbit_point {F : ℕ} (hn : ¬M.E F 0) {p : ℂ} (hp : M.cluster p) :
    ∃ t : ℝ, 0<t ∧ t<F/224 ∧ (M.c:ℂ)+(tick t:ℂ)*(p-M.c) ∈ Hepta.frame 7 1 := by
  obtain ⟨w,hw,he⟩ := M.three_points hp
  exact M.revolve hn hw he

end Hepta.Mirror.Hub

