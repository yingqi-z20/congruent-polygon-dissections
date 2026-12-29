module
public import Hepta.TipEdge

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


variable {t r l : ℝ} {d : Circle}


/-- Normalize the outer two vertices by the direction of the middle vertex. -/
theorem end_coords (M : Hub) (t : ℝ) :
    let z := M.foot t/(tick (t+1/7):ℂ)
    let w := M.foot (t+2/7)/(tick (t+1/7):ℂ)
    w-z=ray (2/7)-conj (ray (2/7)) ∧
    M.foot t/(tick t:ℂ)=ray (2/7)*z ∧
    M.foot (t+2/7)/(tick (t+2/7):ℂ)=conj (ray (2/7))*w := by
  intro z w
  have e₁ : (tick (t+1/7):ℂ)/(tick t:ℂ)=ray (2/7) := by
    rw [ray_tick,ray_tick,← ray_sub];congr 1;ring
  have e₂ : (tick (t+2/7):ℂ)/(tick (t+1/7):ℂ)=ray (2/7) := by
    rw [ray_tick,ray_tick,← ray_sub];congr 1;ring
  have e₃ : (tick t:ℂ)/(tick (t+1/7):ℂ)=conj (ray (2/7)) := by
    rw [ray_tick,ray_tick,← ray_sub,← ray_neg];congr 1;ring
  have e₄ : (tick (t+1/7):ℂ)/(tick (t+2/7):ℂ)=conj (ray (2/7)) := by
    rw [ray_tick,ray_tick,← ray_sub,← ray_neg];congr 1;ring
  unfold z w
  refine ⟨?_,?_,?_⟩
  · rw [foot,foot,sub_div,sub_div,e₂,e₃];ring
  · rw [← e₁];field_simp
  · rw [← e₄];field_simp

theorem Pin.ends (a : M.Pin t) (b : M.Pin (t+2/7)) (hc : 0<M.c) (hn : ¬M.E 112 0)
    (hl : 0<l) (hu : l<1/14) :
    (1+((tick l:ℂ)-1)*(M.foot t/tick t)∉Hepta.frame 7 1) ∧
    (1+((tick (-l):ℂ)-1)*(M.foot (t+2/7)/tick (t+2/7))∉Hepta.frame 7 1) := by
  let z := M.foot t/(tick (t+1/7):ℂ)
  let w := M.foot (t+2/7)/(tick (t+1/7):ℂ)
  have hz : ‖z‖<1 := by
    rw [show z=_ from rfl,norm_div,Circle.norm_coe,div_one]
    exact sun_disk a.held hc hn
  have hw : ‖w‖<1 := by
    rw [show w=_ from rfl,norm_div,Circle.norm_coe,div_one]
    exact sun_disk b.held hc hn
  obtain ⟨he,h₁,h₂⟩ := M.end_coords t
  refine ⟨by rw [h₁];exact ends_ban hz hw he hl hu,?_⟩
  intro hp
  rw [h₂] at hp
  have hq := in_flip hp
  have hcj : conj (tick (-l):ℂ)=(tick l:ℂ) := by
    rw [ray_tick,ray_tick,mul_neg,ray_neg,starRingEnd_self_apply]
  have he' : conj z-conj w=ray (2/7)-conj (ray (2/7)) := by
    rw [← neg_sub,← map_sub,show w-z=_ from he,map_sub,starRingEnd_self_apply,neg_sub]
  rw [map_add,map_one,map_mul,map_sub,hcj,map_one,map_mul,starRingEnd_self_apply] at hq
  exact ends_ban (by rwa [norm_conj]) (by rwa [norm_conj]) he' hl hu hq

end Hepta.Mirror.Hub
