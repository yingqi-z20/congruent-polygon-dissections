module
public import Hepta.Diameter

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hub) {j k : ℕ}


open Q42 Set

theorem no_fourteen : M.a^14≠1 := by
  intro he
  have hf : (M.a^(2*M.F.r))^7=1 := by
    rw [← pow_mul,show 2*M.F.r*7=14*M.F.r by omega,pow_mul,he,one_pow]
  have hg : (M.a^(2*M.F.r))^3=1 := by
    rw [← pow_mul,show 2*M.F.r*3=M.F.r*6 by omega]
    exact (M.rel.mp (M.F.six M.F.basic)).1
  apply M.first_two.1
  change (M.a^(2*M.F.r))^(3*2+1)=1 at hf
  rwa [pow_succ,pow_mul,hg,one_pow,one_mul] at hf

theorem along (i) {x : ℂ} (hx : x∈M.L.P) : M.L.f i x ∈ Hepta.frame 7 1 :=
  M.L.sub i ⟨x,hx,rfl⟩

theorem central {x : ℂ} (hx : x∈M.L.P) : (M.c:ℂ)+x ∈ Hepta.frame 7 1 := by
  have h := M.along 4 hx
  rw [M.third] at h
  cases e : M.rev
  · rw [e] at h;exact h
  rw [e,swapConj_true] at h
  have hu : conj (conj ((M.c:ℂ)+x)) ∈ Hepta.flip (Hepta.frame 7 1) := ⟨_,h,rfl⟩
  rwa [conj_conj,flip_frame] at hu

variable {ρ x y : ℂ} (h : Compass ρ)
include h

theorem short (hx : x∈M.L.P) (hy : y∈M.L.P) : ‖x-y‖ < ‖diagonal ρ‖ := by
  by_contra! hd
  have h₁ := M.central hx
  have h₂ := M.central hy
  have h₃ := M.along 2 hx
  have h₄ := M.along 2 hy
  rw [M.left] at h₃ h₄
  have ht := far_frame h h₁ h₂ (by rwa [add_sub_add_left_eq_sub])
  have hs := far_frame h h₃ h₄
    (by rwa [add_sub_add_left_eq_sub,← mul_sub,norm_mul,Circle.norm_coe,one_mul])
  rw [add_sub_add_left_eq_sub] at ht
  rw [add_sub_add_left_eq_sub,← mul_sub,mul_pow,ht] at hs
  apply M.no_fourteen
  apply Circle.ext
  rw [Circle.coe_pow,Circle.coe_one]
  exact mul_right_cancel₀ (pow_ne_zero _ (diagonal_ne h)) (hs.trans (one_mul _).symm)

theorem no_diameter (i) (hx : x∈M.L.part i) (hy : y∈M.L.part i) :
    ‖x-y‖ < ‖diagonal ρ‖ := by
  obtain ⟨p,hp,rfl⟩ := hx
  obtain ⟨q,hq,rfl⟩ := hy
  rw [← dist_eq_norm,IsometryEquiv.dist_eq,dist_eq_norm]
  exact M.short h hp hq

end Hepta.Mirror.Hub

