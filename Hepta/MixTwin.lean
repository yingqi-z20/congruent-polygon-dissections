module
public import Hepta.MixCone

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hub) {j k : ℕ}

open Petal
open scoped Classical
variable {p : ℂ} (w : Germ M.L p) (g : Iso)

open Gap

open Mix Q42 Filter

theorem twin_hit (hp : p^7=1) (d : Circle) (hd : (ρ^6).re<((d:ℂ)*p^2).re)
    (he : M.occ w M.atRoot d=1) : (M.c:ℂ)+d*(p-M.c)=conj p := by
  apply to_twin hp _ hd
  have ha := M.hit w M.atRoot d (by omega)
  rwa [M.atRoot_apply] at ha

theorem twin_reject (hp : p^7=1) {d : Circle} (hn : d≠1)
    (he : (M.c:ℂ)+d*(p-M.c)=conj p) (hf : ∀ w : Germ M.L p, M.occ w M.atRoot d=1) :
    False := by
  have hu : ‖p‖=1 := crown_unit (by decide) (norm_one : ‖(1:ℂ)‖=1)
    (show p∈crown 7 1 from hp.trans (one_pow _).symm)
  have ht := norm_ne_zero_iff.mp (show ‖p‖≠0 by rw [hu];exact one_ne_zero)
  have hi : p*conj p=1 := by rw [← inv_eq_conj hu,mul_inv_cancel₀ ht]
  have ha : (d:ℂ)*p^2=1 := by
    refine same_cone M.L hp (by simp [norm_pow,hu]) ?_
    intro w
    filter_upwards [M.at_occ w M.atRoot d (hf w)] with x hx
    rw [M.atRoot_apply] at hx
    have hh : 1+(d:ℂ)*p^2*(x/p-1)=p*((M.c:ℂ)+d*(x-M.c)) := by
      conv_lhs => lhs; rw [← hi]
      field_simp
      linear_combination -he
    rw [hh]
    exact (spin_frame hp).mpr hx
  have hm : (d:ℂ)*p=conj p := mul_left_cancel₀ ht (by
    rw [hi,← ha]; ring)
  have hc : (M.c:ℂ)≠0 := ofReal_ne_zero.mpr M.not_origin
  apply hn
  apply Circle.ext
  rw [Circle.coe_one]
  apply mul_right_cancel₀ hc
  linear_combination hm-he

theorem tilt : ∃ w : Germ M.L Mix.tip, ∀ t : ℝ, 0<t → t<2/7 → M.occ w M.atRoot (tick t)≠1 := by
  by_contra! hf
  have hp := Mix.tip_seven
  have hx : (Mix.tip-(M.c:ℂ))≠0 := sub_ne_zero.mpr (fun he => by
    have hh : Mix.tip.re<M.c := (M.center_in Mix.h).1
    rw [he,ofReal_re] at hh
    exact lt_irrefl _ hh)
  have hd (t : ℝ) (hl : 0<t) (hu : t<2/7) : (ρ^6).re<((tick t:ℂ)*Mix.tip^2).re := by
    rw [Mix.tip_square,← Circle.coe_mul,← tick_add]
    exact near_one (by linarith) (by linarith)
  obtain ⟨w⟩ := Germ.exists_germ M.L (subset_convexHull ℝ _
    (show Mix.tip∈crown 7 1 from hp.trans (one_pow _).symm))
  obtain ⟨t,hl,hu,he⟩ := hf w
  have h₁ := M.twin_hit w hp _ (hd t hl hu) he
  apply M.twin_reject hp (tick_unit hl (by linarith)) h₁
  intro v
  obtain ⟨s,hs,hs',ht⟩ := hf v
  have h₂ := M.twin_hit v hp _ (hd s hs hs') ht
  have hr : tick t=tick s := Circle.ext (mul_right_cancel₀ hx
    (add_left_cancel (h₁.trans h₂.symm)))
  rwa [hr]

end Hepta.Mirror.Hub

