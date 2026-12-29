module
public import Hepta.MixPull

@[expose] public section
noncomputable section
namespace Hepta.Mix
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42 Gap


open Filter hiding pi

theorem unit7 {p : ℂ} (hp : p^7=1) : ‖p‖=1 :=
  crown_unit (by decide) (norm_one : ‖(1:ℂ)‖=1) (show p∈crown 7 1 from hp.trans (one_pow _).symm)

theorem arc_bound {v z : ℂ} (hv : ‖v‖=1) (hz : z≠0) (ha : 1+z∈frame 7 1)
    (hb : 1-v*z∈frame 7 1) : v.re≤(ρ^6).re := by
  have he := h.arc_separate (norm_one : ‖(1:ℂ)‖=1) hv hz (by simpa using ha)
    (by rwa [mul_neg,← sub_eq_add_neg])
  have h₁ := pow_le_pow_left₀ (by positivity) he 2
  rw [mul_pow,sq_abs,Complex.sq_norm,normSq_sub,← Complex.sq_norm v,
    normSq_one,hv,one_mul,conj_re] at h₁
  have h₂ := sq_norm_sub_sq_re (ρ^3)
  rw [h.un] at h₂
  rw [show ρ^6=ρ^3*ρ^3 by rw [← pow_add],mul_re]
  linarith

theorem apart (L : Layout 7) {p q A v : ℂ} (hp : p^7=1) (hA : A^7=1)
    (hv : ‖v‖=1) (hn : v^7≠1) (hq : q∈frame 7 1)
    (ht : ∀ w : Germ L p, ∀ᶠ x in (w.U : Filter ℂ), A+v*(x-q)∈frame 7 1) :
    (v*p/A).re≤(ρ^6).re := by
  have h₁ : p≠0 := fun e => by simp [e] at hp
  have h₂ : A≠0 := fun e => by simp [e] at hA
  have hu : ‖v*p/A‖=1 := by rw [norm_div,norm_mul,hv,unit7 hp,unit7 hA];norm_num
  by_cases he : q=p
  · have hw := same_cone L hp hu (by
      intro w
      filter_upwards [ht w] with x hx
      apply (spin_frame hA).mp
      rw [he] at hx
      convert hx using 1
      field_simp)
    exfalso
    apply hn
    have hh := congrArg (fun z : ℂ => z^7) hw
    simpa only [div_pow,mul_pow,hp,hA,one_pow,mul_one,div_one] using hh
  have hf : A+v*(p-q)∈frame 7 1 := by
    obtain ⟨w⟩ := Germ.exists_germ L (subset_convexHull ℝ _ (hp.trans (one_pow _).symm))
    have hc : IsClosed (frame 7 1) := by
      rw [← L.cover]
      exact isClosed_iUnion_of_finite fun i => (L.region i).closed
    have hv' : Continuous (fun x : ℂ => A+v*(x-q)) := by fun_prop
    exact hc.mem_of_tendsto (hv'.continuousAt.mono_left w.near) (ht w)
  apply arc_bound (z:=q/p-1) hu (sub_ne_zero.mpr fun e => he ((div_eq_one_iff_eq h₁).mp e))
  · apply (spin_frame hp).mp
    rwa [add_sub_cancel,mul_div_cancel₀ _ h₁]
  apply (spin_frame hA).mp
  convert hf using 1
  field_simp
  ring

end Hepta.Mix

