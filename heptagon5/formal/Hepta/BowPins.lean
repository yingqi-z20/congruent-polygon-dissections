module
public import Hepta.BowReceive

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


theorem fixed_pin {l : ℕ} {n : Bool} (hl : B.m<l) (hh : l≤3)
    (hn : n=true → B.special=true) (b : Bool) :
    (if n then -M.post l b else M.post l b)∈M.L.P := by
  split
  next h =>
    obtain ⟨he,-,-,-,-,hp⟩ := B.half (hn h)
    rw [show l=3 by omega]
    exact hp b
  exact B.pins l hl hh b

theorem pin_eq (l : ℕ) (b n : Bool) :
    ray ((B.job.rot-(if b then rhs else lhs)+Form.const (if n then 14 else 0)).eval B.angles) *
    (ray (↑(if b then -4*(l:ℤ) else 4*l)/14)+(B.pt.z:ℂ)) =
      (M.u:ℂ)*(if n then -M.post l b else M.post l b) := by
  rw [Form.eval_add,Form.eval_sub,Form.eval_const,ray_add,ray_sub,B.rot]
  have h₁ : (↑(-4*(l:ℤ)):ℝ)/14= -(2*l/7) := by push_cast;ring
  have h₂ : (↑(4*(l:ℤ)):ℝ)/14=2*l/7 := by push_cast;ring
  have h₄ : ray 0=1 := by simp [ray,cis]
  cases b <;> cases n <;>
    simp only [Bool.false_eq_true,ite_true,ite_false,B.lrot,B.rrot,h₁,h₂,post,pt,
      V,ofReal_neg,ray_neg,map_mul,map_sub,conj_ofReal,Circle.coe_inv,
      ← inv_eq_conj (Circle.norm_coe M.b),div_eq_mul_inv] <;> norm_num [ray_one,h₄] <;> ring

theorem pins_ok {l : ℕ} {n : Bool} (hl : B.m<l) (hh : l≤3)
    (hn : n=true → B.special=true) (b : Bool) (j : ℕ) :
    (B.job.pin l b n j).holds B.angles B.pt := by
  rw [Job.pin,f_sub,f_assoc]
  refine ⟨?_,?_⟩
  · change ‖ray _+(B.pt.z:ℂ)‖≤2
    apply (norm_add_le _ _).trans
    rw [unit_ray,Complex.norm_real,Real.norm_eq_abs]
    linarith only [B.pt.az]
  apply B.external
  change M.t+ray _*(ray _+(B.pt.z:ℂ))∈Hepta.frame 7 1
  rw [B.pin_eq,← M.single]
  exact M.along 0 (B.fixed_pin hl hh hn b)

end Hepta.Mirror.Hub.Bar

