module
public import Hepta.SunArc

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


variable (M)

theorem sharp_radius (hn : ¬M.E 64 0) {u : ℂ} (hu : u∈M.L.P) : ‖u‖≤1-M.c := by
  let z := ray (-(2/7))*(‖u‖:ℂ)
  have hz : ‖u‖=‖z‖ := by simp [z,unit_ray]
  obtain ⟨t,ht,hf,he⟩ := M.revolve hn hu hz
  dsimp only [z] at he
  rw [ray_tick,← mul_assoc,← ray_add] at he
  norm_num at hf
  by_contra! h
  exact h.ne (sun_angle he (M.center_in Mix.h).2 h.le
    (abs_lt.mpr ⟨by linarith,by linarith⟩)).2.symm

theorem on_rim (hn : ¬M.E 64 0) (d : Circle)
    (he : g p=(d:ℂ)*((1-M.c:ℝ):ℂ)) (hq : M.q w g 1 false=1) :
    M.occ w g d⁻¹=1 := by
  obtain ⟨t,ht,hf,ho⟩ := M.dense w g hn (M.forks w g 1 hq).1 (d⁻¹*tick (-(1/7)))
  have hh := M.hit w g _ (show 0<M.occ w g (d⁻¹*tick (-(1/7))*tick t) by omega)
  rw [mul_assoc,← tick_add] at ho hh
  rw [he,Circle.coe_mul,Circle.coe_inv,mul_comm (d:ℂ)⁻¹,← mul_assoc, mul_assoc _ _ (d:ℂ),
    inv_mul_cancel₀ (Circle.coe_ne_zero _),mul_one,ray_tick] at hh
  norm_num at hf
  obtain ⟨he,-⟩ := sun_angle hh (M.center_in Mix.h).2 le_rfl
    (abs_lt.mpr ⟨by linarith,by linarith⟩)
  rwa [show -((1:ℝ)/7)+t=0 by linarith, tick_zero,mul_one] at ho

end Hepta.Mirror.Hub

