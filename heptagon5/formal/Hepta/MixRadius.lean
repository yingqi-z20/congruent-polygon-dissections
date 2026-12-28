module
public import Hepta.MixForward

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


theorem two_norm : ‖V 2-1‖=2*Real.sin (2/7*pi) := by
  rw [show V 2=(tick (2/7):ℂ) by rw [v2,ray_tick];congr 1;ring,
    Gap.phase,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos
    (mul_pos two_pos (sin_turn (by norm_num) (by norm_num))),norm_mul,unit_ray,norm_I,one_mul,mul_one]

theorem far_point (hp : M.pair (V 2)) (hc : M.c<0) :
    ∃ w∈M.L.P, Real.sin (2/7*pi)≤‖w‖ := by
  obtain ⟨i,hi,hv⟩ : ∃ i, (i=0 ∨ i=1) ∧ V 2∈M.L.part i := by
    rcases hp with hp|hp
    · exact ⟨0,.inl rfl,hp⟩
    exact ⟨1,.inr rfl,hp⟩
  obtain ⟨w,hw,he⟩ := hv
  obtain ⟨v,hv,hf⟩ := M.together (M.outside_one hc) i hi
  have hu : 2*Real.sin (2/7*pi)≤‖w‖+‖v‖ := by
    rw [← two_norm,← he,← hf,← dist_eq_norm,IsometryEquiv.dist_eq,dist_eq_norm]
    exact norm_sub_le _ _
  rcases le_total ‖w‖ ‖v‖ with h|h
  · exact ⟨_,hv,by linarith⟩
  exact ⟨_,hw,by linarith⟩

theorem long_radius (hc : 28/100 < -M.c) (hn : ¬M.E 112 0) :
    ∃ w∈M.L.P, Real.sin (2/7*pi)≤‖w‖ := by
  apply M.far_point _ (by linarith)
  exact Classical.byContradiction (fun ht => M.no_second hc hn (M.packed (vertex_frame 2) ht))

theorem middle_ray {F : ℕ} (hn : ¬M.E F 0) {w : ℂ} (hw : w∈M.L.P) :
    ∃ s : ℝ, |s|<F/224 ∧
      (M.c:ℂ)-ray s*(‖w‖:ℂ)∈Hepta.frame 7 1 := by
  let v := -(ray (-(F/224))*(‖w‖:ℂ))
  have he : ‖w‖=‖v‖ := by simp [v,unit_ray]
  obtain ⟨t,ht,hu,hq⟩ := M.revolve hn hw he
  refine ⟨2*t+ -(F/224),abs_lt.mpr ⟨by linarith,by linarith⟩,?_⟩
  rw [ray_add,← ray_tick,mul_assoc,sub_eq_add_neg,← mul_neg]
  exact hq

end Hepta.Mirror.Hub

