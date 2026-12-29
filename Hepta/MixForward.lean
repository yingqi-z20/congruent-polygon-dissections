module
public import Hepta.MixDisk
public import Hepta.MixShortSum

@[expose] public section
noncomputable section
namespace Hepta.Mix
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42 Gap

theorem sn27 : 700671/10000000 ≤ Real.sin ((1/7-27/224)*pi) ∧ Real.sin ((1/7-27/224)*pi) ≤ 700675/10000000 := by
  have h := Dial.sin_at (x:=1/7-27/224) 21705523200 700673 (by norm_num [Dial.scale,Dial.stride]) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem sd27 : 4959456/10000000 ≤ Real.sin ((2/7-27/224)*pi) ∧ Real.sin ((2/7-27/224)*pi) ≤ 4959460/10000000 := by
  have h := Dial.sin_at (x:=2/7-27/224) 160620871680 4959458 (by norm_num [Dial.scale,Dial.stride]) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem sn164 : -560707/10000000 ≤ Real.sin ((2/7+164/224)*pi) ∧ Real.sin ((2/7+164/224)*pi) ≤ -560703/10000000 := by
  have h := Dial.sin_at (x:=2/7+164/224) 989771857920 (-560705) (by norm_num [Dial.scale,Dial.stride]) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem sd164 : 7456419/10000000 ≤ Real.sin ((164/224)*pi) ∧ Real.sin ((164/224)*pi) ≤ 7456423/10000000 := by
  have h := Dial.sin_at (x:=164/224) 711941160960 7456421 (by norm_num [Dial.scale,Dial.stride]) (by decide +kernel)
  norm_num at h ⊢
  exact h


def V (j : ℕ) := ray (2*j/7)
theorem vertex (j : ℕ) : V j=ρ^(6*j) := by
  rw [V,rho_ray]
  congr 1
  push_cast
  ring
theorem vertex_frame (j : ℕ) : V j ∈ Hepta.frame 7 1 := by
  rw [vertex]
  exact subset_convexHull ℝ _ ((h.corner j).trans (one_pow _).symm)
theorem vertex_seven (j : ℕ) : V j^7=1 := by rw [vertex];exact h.corner j
theorem v1 : V 1=ray (2/7) := by norm_num [V]
theorem v2 : V 2=ray (4/7) := by norm_num [V]
theorem v3 : V 3=tip := by rw [vertex];rfl

theorem forward_det (x t f : ℝ) :
    Real.sin ((x+t)*pi)*Real.sin (f*pi)-Real.sin ((x+f)*pi)*Real.sin (t*pi)=
    Real.sin (x*pi)*Real.sin ((f-t)*pi) := by
  simp only [add_mul,sub_mul,Real.sin_add,Real.sin_sub]
  ring

theorem reaches {c x t f : ℝ} (hc : c<0) (hx : 0<x) (hs : x<1) (ht : 0<t) (hu : t<f)
    (hf : f<1) (hq : (c:ℂ)+(tick t:ℂ)*(ray x-c)∈Hepta.frame 7 1) :
    Real.sin ((x+f)*pi)<c*Real.sin (f*pi) := by
  have he := sweep_one hc ht (hu.trans hf) x hq
  apply lt_of_mul_lt_mul_right _ (sin_turn ht (hu.trans hf)).le
  have h₁ := mul_pos (sin_turn hx hs) (sin_turn (s:=f-t) (by linarith) (by linarith))
  linarith only [h₁,forward_det x t f,mul_le_mul_of_nonneg_right he (sin_turn (ht.trans hu) hf).le]

end Hepta.Mix

namespace Hepta.Mirror.Hub
open Mix Gap
open Real (pi)
variable (M : Hub)

theorem cutoff {F : ℕ} {x : ℝ} (hc : M.c<0) (hn : ¬M.E F 0) (hf : F<224)
    (hx : 0<x) (hs : x<1)
    (h : M.c*Real.sin (F/224*pi)≤Real.sin ((x+F/224)*pi)) : ¬M.cluster (ray x) := by
  intro hp
  obtain ⟨t,ht,hu,hq⟩ := M.orbit_point hn hp
  have ha : (F:ℝ)<224 := by exact_mod_cast hf
  exact h.not_gt (reaches hc hx hs ht hu (by linarith) hq)

theorem no_second (hc : 28/100 < -M.c) (hn : ¬M.E 112 0) : ¬M.cluster (V 2) := by
  rw [v2]
  apply M.cutoff (by linarith) hn (by decide) (by norm_num) (by norm_num)
  rw [show (112:ℕ)/(224:ℝ)=1/2 by norm_num,add_mul,show (1:ℝ)/2*pi=pi/2 by ring,
    Real.sin_pi_div_two,Real.sin_add_pi_div_two]
  linarith [secondCos.1]

theorem no_second_small (hc : M.c<0) (hn : ¬M.E 72 0) : ¬M.cluster (V 2) := by
  rw [v2]
  apply M.cutoff hc hn (by decide) (by norm_num) (by norm_num)
  exact (mul_nonpos_of_nonpos_of_nonneg hc.le (sin_turn (by norm_num) (by norm_num)).le).trans
    (sin_turn (by norm_num) (by norm_num)).le

theorem no_first (hc : 13/100 < -M.c) (hn : ¬M.E 164 0) : ¬M.cluster (V 1) := by
  rw [v1]
  apply M.cutoff (by linarith) hn (by decide) (by norm_num) (by norm_num)
  rw [Nat.cast_ofNat]
  linarith only [hc,sn164.1,mul_le_mul_of_nonpos_left sd164.1 (by linarith : M.c≤0)]

end Hepta.Mirror.Hub

