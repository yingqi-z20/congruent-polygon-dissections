module
public import Hepta.CutArc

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

open Q42 Filter Topology

theorem near_occ (d : Circle) (he : M.occ w g d=1) :
    ∀ᶠ x in (w.U : Filter ℂ), (M.c:ℂ)+d*g x∈interior (Hepta.frame 7 1) := by
  have hm : w.mother (M.place g d false) := M.at_occ w g d he
  obtain ⟨i,hi⟩ := (w.coverage _).mp hm
  refine (w.interior_label _ _ hi).mono fun x hx => ?_
  exact interior_mono (M.L.sub i) hx

theorem inner_occ :
    ∃ z : ℂ, z≠0 ∧ ∀ d : Circle, d^M.h=1 → M.occ w g d=1 →
      (M.c:ℂ)+d*z∈interior (Hepta.frame 7 1) := by
  have ht : ∀ᶠ x in (w.U : Filter ℂ), ∀ d : Cycle M.h, M.occ w g d.val=1 →
      (M.c:ℂ)+d.val*g x∈interior (Hepta.frame 7 1) := by
    apply eventually_all.mpr
    intro d
    by_cases he : M.occ w g d.val=1
    · exact (M.near_occ w g d.val he).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => (he h).elim
  obtain ⟨x,hx,hn⟩ := (ht.and (fresh w g)).exists
  exact ⟨g x,hn,fun d hd => hx ⟨d,hd⟩⟩

theorem horz (h : ∀ z : ℂ, z≠0 → ∃ d : Circle, d^M.h=1 ∧ M.occ w g d=1 ∧
      2*Real.pi≤2*|(z*d).arg|+M.width) (z : ℂ) (hz : z≠0) :
    ∃ d : Circle, d^M.h=1 ∧ M.occ w g d=1 ∧ ((d:ℂ)*z).re≤0 := by
  obtain ⟨d,hd,he,hu⟩ := h z hz
  refine ⟨d,hd,he,?_⟩
  rw [mul_comm]
  by_contra! hn
  have := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hn)
  linarith [M.width_le]

theorem between : ∃ x y : ℂ, x∈interior (Hepta.frame 7 1) ∧
    y∈interior (Hepta.frame 7 1) ∧ x.re≤M.c ∧ M.c≤y.re := by
  obtain ⟨p,w,g,h⟩ := M.surrounds
  obtain ⟨z,hz,hf⟩ := M.inner_occ w g
  obtain ⟨d,hd,hd',hx⟩ := M.horz w g h z hz
  obtain ⟨a,ha,ha',hy⟩ := M.horz w g h (-z) (neg_ne_zero.mpr hz)
  rw [mul_neg,neg_re] at hy
  exact ⟨_,_,hf _ hd hd',hf _ ha ha',by rw [add_re,ofReal_re];linarith,
    by rw [add_re,ofReal_re];linarith⟩

theorem center_in {ρ : ℂ} (h : Compass ρ) : (ρ^18).re<M.c ∧ M.c<1 := by
  obtain ⟨x,y,hx,hy,he,hf⟩ := M.between
  constructor
  · obtain ⟨ε,hε,hu⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    have hm : x-((ε/2:ℝ):ℂ) ∈ Metric.ball x ε := by
      rw [Metric.mem_ball,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
      linarith
    obtain ⟨p,hp,hj⟩ := maximize (hu hm) (-reCLM.toLinearMap)
    change -(x-((ε/2:ℝ):ℂ)).re ≤ -p.re at hj
    rw [sub_re,ofReal_re] at hj
    have hv : (ρ^18).re ≤ p.re := by
      obtain ⟨i,hi,rfl⟩ := h.seventh.eq_pow_of_pow_eq_one
        ((show p^7=(1:ℂ)^7 from hp).trans (one_pow _))
      rw [← pow_mul]
      exact (far_re h hi).1
    linarith
  obtain ⟨ε,hε,hu⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  have hm : y+((ε/2:ℝ):ℂ) ∈ Metric.ball y ε := by
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (by positivity)]
    linarith
  have ht := (re_le_norm _).trans (frame_disk (hu hm))
  rw [add_re,ofReal_re] at ht
  linarith

end Hepta.Mirror.Hub

