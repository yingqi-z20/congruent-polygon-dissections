module
public import Hepta.MixReverse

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

open Mix Q42
open Filter hiding pi
open Real (pi)

variable {x y : ℝ}


theorem arranged (hr : M.rev=true) (hn : ¬M.AP)
    (ha : tick x=M.a) (hb : tick y=M.b) (hx : 0<x) (hy : x<y) (ht : y<1) :
    ∃ (N : Hub) (s t : ℝ), N.h=M.h ∧ N.c=M.c ∧ N.Normal s t := by
  rcases lt_trichotomy (x+y) 1 with he|he|he
  · exact ⟨M,x,y,rfl,rfl,hr,hn,hx,hy,he,ha,hb⟩
  · apply False.elim
    exact hn (.inl (by rw [← ha,← hb,← tick_add,he,tick_one]))
  refine ⟨M.dual.swap,1-y,1-x,M.F.reverse_h,rfl,hr,M.dual.swap_not_ap (M.dual_non hr hn),
    by linarith,by linarith,by linarith,?_,?_⟩
  · rw [tick_sub,tick_one,hb,one_div,swap_a,M.dual_b]
  rw [tick_sub,tick_one,ha,one_div,swap_b,M.dual_a]

theorem normalize_mix (hr : M.rev=true) (hn : ¬M.AP) :
    ∃ (N : Hub) (s t : ℝ), N.h=M.h ∧ N.c=M.c ∧ N.Normal s t := by
  obtain ⟨x,hx,hu,ha⟩ := tick_in M.a
  obtain ⟨y,hy,hv,hb⟩ := tick_in M.b
  obtain ⟨h₀,h₁,h₂⟩ := M.tilt_seventh
  have hx' : 0<x := lt_of_le_of_ne hx (fun he => h₀ (by rw [← ha,← he,tick_zero,one_pow]))
  have hy' : 0<y := lt_of_le_of_ne hy (fun he => h₁ (by rw [← hb,← he,tick_zero,one_pow]))
  rcases lt_trichotomy x y with he|he|he
  · exact M.arranged hr hn ha hb hx' he hv
  · exact False.elim (h₂ (by rw [← ha,← hb,he]))
  exact M.swap.arranged hr (M.swap_not_ap hn) hb ha hy' he hu

variable {M}
namespace Normal
variable (a : M.Normal x y)
include a

theorem steps : M.Steps x (1-y) := by
  have := a.xp
  have := a.bounded
  refine ⟨a.mix,a.xp,by linarith,a.ha,?_⟩
  rw [neg_sub,tick_sub,tick_one,div_one,a.hb]

theorem diff : y-x≤19/21 := by linarith [M.not_short a.steps]

theorem no_edge : y-x≠5/7 := by
  intro h
  apply M.tilt_seventh.2.2
  apply div_eq_one.mp
  rw [← div_pow,← a.ha,← a.hb,← tick_sub,← tick_nat]
  exact tick_iff.mpr ⟨-5,by push_cast;linarith⟩

theorem y_big (hc : M.c<0) : 2/7<y := by
  obtain ⟨w,ho,hq⟩ := M.lower_seed hc
  have h := M.balance w M.atRoot 1
  rw [ho,a.mix,one_mul,one_mul] at h
  have hs : M.occ w M.atRoot M.a=1 ∨ M.occ w M.atRoot M.b=1 := by
    have hu := M.occ_bound w M.atRoot M.a
    have hv := M.occ_bound w M.atRoot M.b
    have h₁ := M.forks w M.atRoot 1
    simp only [one_mul] at h₁
    simp only [Bool.not_true] at h
    by_cases he : M.q w M.atRoot 1 false=1
    · exact .inl (h₁ he).2.1
    simp only [occ,a.mix] at hu hv ⊢
    omega
  rcases lt_trichotomy y (2/7) with hy|hy|hy
  · exfalso
    have hx := a.xp
    have ht := a.xy
    rcases hs with hs|hs
    · exact hq x (by linarith) (by linarith) hx.ne' (by rwa [a.ha])
    exact hq y (by linarith) hy (by linarith) (by rwa [a.hb])
  · exfalso
    apply M.tilt_seventh.2.1
    rw [← a.hb,← tick_nat]
    exact tick_iff.mpr ⟨2,by push_cast;linarith⟩
  exact hy

end Normal
end Hepta.Mirror.Hub

