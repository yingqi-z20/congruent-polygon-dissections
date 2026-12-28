module
public import Hepta.SunDistance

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


def Strip (M : Hub) (s : ℝ) := ∀ e, peg e → ∃ p : ℂ, p^7=1 ∧ M.Sole p ∧
  (tick (s+1/2+e):ℂ)=p/(M.u:ℂ)

theorem strip_of (hc : 0<M.c) (hn : ¬M.E 64 0) : ∃ s, M.Strip s := by
  obtain ⟨t,_,_,ht⟩ := tick_in M.u
  have hf (e b s : ℝ) (p : ℂ) (ha : p^7=1) (hp : M.Sole p)
      (he : s+1/2+e=b-t) (hb : (tick b:ℂ)=p) :
      ∃ p : ℂ, p^7=1 ∧ M.Sole p ∧ (tick (s+1/2+e):ℂ)=p/(M.u:ℂ) :=
    ⟨p,ha,hp,by rw [he,tick_sub,ht,Circle.coe_div,hb]⟩
  have hpos (j : ℕ) : (tick (j/7):ℂ)=V j := by rw [ray_tick,V];congr 1;ring
  have hneg (j : ℕ) : (tick (-(j/7)):ℂ)=conj (V j) := by
    rw [tick_neg,Circle.coe_inv,inv_eq_conj (Circle.norm_coe _),hpos]
  have hs (j : ℕ) : conj (V j)^7=1 := by rw [← map_pow,vertex_seven,map_one]
  rcases sun_three hc hn with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩
  · refine ⟨2/7-t-1/2,?_⟩
    rintro e (rfl|rfl|rfl)
    · exact hf _ _ _ _ (vertex_seven 1) h₁ (by push_cast;ring) (hpos 1)
    · exact hf _ _ _ _ (vertex_seven 2) h₂ (by push_cast;ring) (hpos 2)
    exact hf _ _ _ _ (vertex_seven 3) h₃ (by push_cast;ring) (hpos 3)
  refine ⟨-(2/7)-t-1/2,?_⟩
  rintro e (rfl|rfl|rfl)
  · exact hf _ _ _ _ (hs 3) h₃ (by push_cast;ring) (hneg 3)
  · exact hf _ _ _ _ (hs 2) h₂ (by push_cast;ring) (hneg 2)
  exact hf _ _ _ _ (hs 1) h₁ (by push_cast;ring) (hneg 1)

namespace Strip
variable {s : ℝ} (hs : M.Strip s)
include hs

theorem offset (k : ℤ) : M.Strip (s+k) := by
  intro e he
  obtain ⟨p,hp,hf,ht⟩ := hs e he
  exact ⟨p,hp,hf,by rw [show s+k+1/2+e=s+1/2+e+k by ring,tick_add,
    tick_iff.mpr ⟨k,rfl⟩,mul_one,ht]⟩

theorem support {d : Circle} {t : ℝ} (hh : 9<M.h) (hn : ¬M.E 64 0)
    (hd : d^M.h=1) (ht : tick t=d) (hw : (d:ℂ)*((1-M.c:ℝ):ℂ)∈M.L.P)
    (b : Bool) (hb : b=true → M.Anchored d) :
    ∃ n : ℤ, |14*(t-s-n)| < (if b then 3 else 4:ℝ) := by
  let r : ℝ := if b then 1/7 else 1/14
  rw [show (if b then 3 else 4:ℝ)=5-14*r by unfold r;cases b <;> norm_num]
  apply enclose (by unfold r;cases b <;> norm_num)
  intro e he k
  obtain ⟨p,hp,hf,hz⟩ := hs e he
  have hm : (tick (t-(s+1/2+e)-k):ℂ)=(M.u:ℂ)*d/p := by
    rw [tick_sub,tick_iff.mpr ⟨k,rfl⟩,div_one,tick_sub,ht,Circle.coe_div,hz,div_div_eq_mul_div,
      mul_comm]
  unfold r
  split
  next hy =>
    apply outside_two
    · rw [hm];exact hf.direct hp hh hn hd hw (hb hy)
    rw [hm,div_pow,hp,div_one]
    have hd' : (d⁻¹)^M.h=1 := by rw [inv_pow,hd,inv_one]
    simpa only [Circle.coe_inv,div_inv_eq_mul] using M.ratio_seven hh hd'
  apply Mix.outside_one
  rw [hm]
  exact hf.support hp hh hn hd hw

end Strip
end Hepta.Mirror.Hub

