module
public import Hepta.GapCycle

@[expose] public section
noncomputable section
namespace Hepta.Mix
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42 Gap

def ρ := root 42
theorem h : Compass ρ := ⟨root_primitive (by decide),isolating⟩

def tip := ρ^18
theorem tip_seven : tip^7=1 := h.corner 3
theorem tip_unit : ‖tip‖=1 := h.un 18
theorem tip_ne : tip≠0 := norm_ne_zero_iff.mp (by rw [tip_unit];norm_num)
theorem tip_inv : tip*conj tip=1 := by rw [← inv_eq_conj tip_unit,mul_inv_cancel₀ tip_ne]
theorem tip_square : tip^2=(tick (-(1/7)):ℂ) := by
  rw [tip,← pow_mul,show 18*2=36 by rfl,h.reverse 36 6 rfl,tick_neg,Circle.coe_inv,
    inv_eq_conj (Circle.norm_coe _),ρ,root_pow,tc]
  congr 2
  norm_num [step]
  ring

theorem cos_turn : (ρ^6).re=Real.cos (2*pi/7) := by
  rw [ρ,root_pow,cis,exp_ofReal_mul_I_re]
  congr 1
  norm_num [step]
  ring

theorem near_one {t : ℝ} (hl : -(1/7)<t) (hu : t<1/7) :
    (ρ^6).re < (tick t:ℂ).re := by
  rw [cos_turn,tc,cis,exp_ofReal_mul_I_re,← Real.cos_abs (t*(2*pi))]
  apply Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
  rw [abs_mul,abs_of_pos (by positivity : 0<2*pi)]
  exact (mul_lt_mul_of_pos_right (abs_lt.mpr ⟨hl,hu⟩) (by positivity : 0<2*pi)).trans_eq
    (by ring)

theorem reflected {z d : ℂ} (hz : 1+z∈frame 7 1) (he : z= -d*conj z)
    (hd : (ρ^6).re<d.re) : z=0 := by
  by_contra hn
  have hu : (z^2).re = -d.re*normSq z := by
    have hh : z^2= -d*(normSq z:ℂ) := by
      rw [← mul_conj,pow_two,mul_comm z (conj z),← mul_assoc,← he]
    rw [hh,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,neg_re]
  have hw : (ρ^6).re = 1-2*(ρ^3).im^2 := by
    have ht := sq_norm_sub_sq_re (ρ^3)
    rw [h.un] at ht
    rw [show ρ^6=ρ^3*ρ^3 by rw [← pow_add],mul_re]
    linarith
  have hv := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (h.depth hz) 2
  rw [mul_pow,sq_abs,Complex.sq_norm,neg_sq] at hv
  have hs := sq_norm_sub_sq_re z
  rw [Complex.sq_norm] at hs
  rw [pow_two,mul_re] at hu
  rw [hw] at hd
  linarith only [hu,hs,hv,mul_lt_mul_of_pos_right hd (normSq_pos.mpr hn)]

theorem to_twin {p : ℂ} (hp : p^7=1) {c : ℝ} {d : Circle}
    (hc : (c:ℂ)+d*(p-c) ∈ frame 7 1) (hd : (ρ^6).re < ((d:ℂ)*p^2).re) :
    (c:ℂ)+d*(p-c)=conj p := by
  have hu : ‖p‖=1 := crown_unit (by decide) (norm_one : ‖(1:ℂ)‖=1)
    (show p∈crown 7 1 from hp.trans (one_pow _).symm)
  have hn := norm_ne_zero_iff.mp (show ‖p‖≠0 by rw [hu];exact one_ne_zero)
  have hi : p*conj p=1 := by rw [← inv_eq_conj hu,mul_inv_cancel₀ hn]
  let q := (c:ℂ)+d*(p-c)
  have hf : 1+p*(q-conj p) ∈ frame 7 1 := by
    rw [mul_sub,hi,add_sub_cancel]
    exact (spin_frame hp).mpr hc
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (reflected hf _ hd)).resolve_left hn
  unfold q
  simp only [map_mul,map_add,map_sub,conj_conj,conj_ofReal]
  rw [← inv_eq_conj hu,← inv_eq_conj (Circle.norm_coe _)]
  have := Circle.coe_ne_zero d
  field_simp
  ring

end Hepta.Mix

