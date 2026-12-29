module
public import Hepta.MixWrap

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

theorem inside_hub : |M.c|<1 := by
  have hl : -(1:ℝ)≤Mix.tip.re := by
    have ha := abs_re_le_norm Mix.tip
    rw [tip_unit] at ha
    exact (abs_le.mp ha).1
  have ⟨hu,hv⟩ := M.center_in Mix.h
  exact abs_lt.mpr ⟨hl.trans_lt hu,hv⟩

theorem no_spin {z : ℂ} (hz : ((M.c:ℂ)+z)^7=1)
    (hx : 0<x) (hy : 0<y) (hs : x+y<2/7)
    (ha : (M.c:ℂ)+tick x*z∈Hepta.frame 7 1)
    (hb : (M.c:ℂ)+tick (-y)*z∈Hepta.frame 7 1) : False := by
  have hu : ‖(M.c:ℂ)+z‖=1 :=
    crown_unit (by decide) (norm_one : ‖(1:ℂ)‖=1) (hz.trans (one_pow _).symm)
  have hn : (M.c:ℂ)+z≠0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  have h₀ : z≠0 := fun he => by
    rw [he,add_zero,Complex.norm_real,Real.norm_eq_abs] at hu
    exact M.inside_hub.ne hu
  have hr (d : Circle) (h : (M.c:ℂ)+d*z∈Hepta.frame 7 1) :
      1+((d:ℂ)-1)*(z/(M.c+z))∈Hepta.frame 7 1 := by
    apply (spin_frame hz).mp
    rwa [mul_add,mul_one,mul_left_comm _ ((d:ℂ)-1),mul_div_cancel₀ _ hn,
      sub_mul,one_mul,add_assoc,add_sub_cancel]
  have hv : tick (1-y)=tick (-y) := by rw [back_turn,tick_neg]
  have h := short_cone (div_ne_zero h₀ hn) hx (by linarith)
    (y:=1-y) (by linarith) (by linarith) (hr _ ha) (by rw [hv];exact hr _ hb)
  linarith

theorem both_lit (h : M.Steps x y) (he : M.q w g 1 false=1)
    (hf : M.q w g M.bend true=0) :
    M.occ w g 1=1 ∧ M.occ w g M.a=1 ∧ M.occ w g M.b=1 ∧
    M.occ w g (M.a*M.a)=1 ∧ M.occ w g (M.b*M.b)=1 := by
  let D := M.track w g h 1
  have hl : D.Lone := by
    have hb : tick (x-y)=M.bend := by rw [sub_eq_add_neg,tick_add,h.ha,h.hb,bend]
    simp [Mix.Line.Lone,D,track,tick_zero,he,hb,hf]
  have first {a b : ℝ} (T : Mix.Line a b) (h₀ : T.Lone) : T.J (a+a)=1 := by
    rcases T.after_a h₀ with ht|ht
    · exact (T.threeP ht).2.1
    rw [← two_mul]
    exact (T.threeN ht).1
  obtain ⟨ha,hb,hc⟩ := M.forks w g 1 he
  refine ⟨ha,by simpa using hb,by simpa using hc,?_,?_⟩
  · simpa [D,track,tick_add,h.ha] using first D hl
  have hv : -(y+y)=(-y)+(-y) := by ring
  simpa only [D,track,Mix.Line.rev,hv,tick_add,h.hb,one_mul] using first D.rev hl.flip

theorem inner_block (h : M.Steps x y) (hs : x+y<2/21)
    (he : M.q w g 1 false=1) (hf : M.q w g M.bend true=0) :
    ((M.c:ℂ)+g p)^7≠1 ∧ ((M.c:ℂ)+M.a*g p)^7≠1 ∧ ((M.c:ℂ)+M.b*g p)^7≠1 := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := M.both_lit w g h he hf
  have h₅ (d : Circle) (ht : M.occ w g d=1) := M.hit w g d (by omega)
  refine ⟨fun he => M.no_spin he h.xp h.yp (by linarith) ?_ ?_,?_⟩
  · rw [h.ha];exact h₅ _ h₁
  · rw [h.hb];exact h₅ _ h₂
  have aux {d : Circle} (hx : M.occ w g (d*d)=1) {u : ℝ}
      (ht : 0<u) (hu : u<1/7) (hd : d=tick u ∨ d=tick (-u)) : ((M.c:ℂ)+d*g p)^7≠1 := by
    intro hz
    have hy : (M.c:ℂ)+d*((d:ℂ)*g p)∈Hepta.frame 7 1 := by
      rw [← mul_assoc,← Circle.coe_mul]; exact h₅ _ hx
    have hm : (M.c:ℂ)+(↑(d⁻¹):ℂ)*((d:ℂ)*g p)∈Hepta.frame 7 1 := by
      simpa [Circle.coe_inv,inv_mul_cancel_left₀ (Circle.coe_ne_zero _)] using h₅ 1 h₀
    rcases hd with rfl|rfl
    · rw [← tick_neg] at hm
      exact M.no_spin hz ht ht (by linarith) hy hm
    rw [← tick_neg,neg_neg] at hm
    exact M.no_spin hz ht ht (by linarith) hm hy
  exact ⟨aux h₃ h.xp (by linarith [h.yp]) (.inl h.ha.symm),
    aux h₄ h.yp (by linarith [h.xp]) (.inr h.hb.symm)⟩

end Hepta.Mirror.Hub

