module
public import Hepta.BowParam

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub.Bar
open Complex Jet
open scoped ComplexConjugate

open Gr
variable {M : Hub} (B : M.Bar) {j k : ℕ}

open Petal
open scoped Classical
open Bow

open Gap

open Mix Q42
open Filter hiding pi
open Real (pi)

variable {x y : ℝ}


theorem facet {x : ℂ} (hx : x∈Hepta.frame 7 1) (j : ℕ) :
    (ray (Bow.normal j/14)*x).re≤Real.cos (1/7*pi) := by
  have hh := Mix.h.cap hx j
  rw [Mix.apothem,rho_ray] at hh
  rw [show (Bow.normal j:ℝ)/14=↑(6*j+3:ℕ)/21 by unfold Bow.normal;push_cast;ring]
  exact hh

theorem internal (j : ℕ) (v : ℤ) (p : Form)
    (hw : ‖ray (v/14)-M.t‖≤2)
    (hf : (M.c:ℂ)+ray (p.eval B.angles)*(ray (v/14)-M.t)∈Hepta.frame 7 1) :
    (Shot.mk .inner (Bow.normal j) v (Bow.phase j+p)).holds B.angles B.pt := by
  refine ⟨hw,?_⟩
  change -(-M.c)*Real.cos _ + (ray ((Bow.phase j+p).eval B.angles)*(ray (v/14)-M.t)).re
    ≤ Real.cos (1/7*pi)
  have hh := facet hf j
  rw [mul_add,add_re,mul_re (ray _) (M.c:ℂ),ofReal_re,ofReal_im,mul_zero,sub_zero,
    ray_real,← mul_assoc,← ray_add] at hh
  rw [neg_neg,mul_comm M.c,Form.eval_add,Bow.phase,Form.eval_const]
  exact hh

theorem external {u : ℂ} (j : ℕ) (p : Form)
    (hf : M.t+ray (p.eval B.angles)*u∈Hepta.frame 7 1) :
    (ray (Bow.normal j/14)*M.t).re + (ray ((Bow.phase j+p).eval B.angles)*u).re≤Real.cos (1/7*pi) := by
  have hh := facet hf j
  rw [mul_add,add_re,← mul_assoc,← ray_add] at hh
  rw [Form.eval_add,Bow.phase,Form.eval_const]
  exact hh

theorem turn (k : ℕ) {w : ℂ} (hw : w∈M.L.P) :
    (M.c:ℂ)+ray ((Bow.axis k).eval B.angles)*w∈Hepta.frame 7 1 := by
  unfold Bow.axis
  split
  · rw [B.lrot,← M.left]
    exact M.along 2 hw
  split
  · rw [B.rrot,← M.right]
    exact M.along 3 hw
  simpa [ray,cis] using M.central hw

theorem f_assoc (p q r : Form) : p+q+r=p+(q+r) := by
  change Form.mk (p.k+q.k+r.k) (p.a+q.a+r.a) (p.b+q.b+r.b) (p.c+q.c+r.c) =
    Form.mk (p.k+(q.k+r.k)) (p.a+(q.a+r.a)) (p.b+(q.b+r.b)) (p.c+(q.c+r.c))
  simp only [add_assoc]

theorem f_sub (p q r : Form) : p+q-r=p+(q-r) := f_assoc _ _ (-r)

theorem before (e : Bool) (k j : ℕ) :
    (B.job.base e k j).holds B.angles B.pt := by
  obtain ⟨_,w,hw,ha,-⟩ := B.ending e
  rw [Job.base,f_sub]
  apply B.internal _ _ _ (displacement hw ha)
  rw [Form.eval_sub,ray_sub,B.rot,← ha,M.single,add_sub_cancel_left,← mul_assoc,
    div_mul_cancel₀ _ (Circle.coe_ne_zero _)]
  exact B.turn k hw

end Hepta.Mirror.Hub.Bar

