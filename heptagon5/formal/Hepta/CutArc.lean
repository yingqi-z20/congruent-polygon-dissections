module
public import Hepta.CutFree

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

open Real (pi)

theorem unroll {x : ℂ} (hx : x≠0) (a : Circle)
    (h : |(x*a).arg-x.arg| + |(a:ℂ).arg| < 2*pi) :
    (x*a).arg=x.arg+(a:ℂ).arg := by
  obtain ⟨hl,hu⟩ := abs_lt.mp (lt_sub_iff_add_lt.mpr h)
  have he := le_abs_self (a:ℂ).arg
  have hf := neg_le_abs (a:ℂ).arg
  apply arg_mul hx (Circle.coe_ne_zero _)
  constructor
  · by_contra! ht
    have := arg_mul_of_le_neg_pi ht
    linarith
  by_contra! ht
  have := arg_mul_of_pi_lt ht
  linarith

def width := max |(M.a:ℂ).arg| |(M.b:ℂ).arg|

theorem width_le : M.width≤pi := max_le (abs_arg_le_pi _) (abs_arg_le_pi _)

theorem surrounds :
    ∃ (p : ℂ) (w : Germ M.L p) (g : Iso), ∀ z : ℂ, z≠0 →
    ∃ d : Circle, d^M.h=1 ∧ M.occ w g d=1 ∧ 2*pi≤2*|(z*d).arg|+M.width := by
  obtain ⟨p,w,g,hn⟩ := M.uncut M.a_arg (M.b:ℂ).arg
  refine ⟨p,w,g,fun z hz => ?_⟩
  by_contra! h
  let P (x : Circle) := (z*x).arg
  have aux (a : Circle) (ha : a^M.h=1) (hu : |(a:ℂ).arg|≤M.width) :
      M.Rises w g P a (a:ℂ).arg := by
    intro x hx h₀ h₁
    have h₂ := h x hx h₀
    have h₃ := h (x*a) (by rw [mul_pow,hx,ha,one_mul]) h₁
    rw [Circle.coe_mul,← mul_assoc] at h₃
    unfold P
    rw [Circle.coe_mul,← mul_assoc]
    apply unroll (mul_ne_zero hz (Circle.coe_ne_zero _))
    linarith only [h₂,h₃,hu,abs_sub (z*(x:ℂ)*a).arg (z*x).arg]
  exact hn ⟨P,aux _ M.roots.1 (le_max_left ..),aux _ M.roots.2.1 (le_max_right ..)⟩

end Hepta.Mirror.Hub

