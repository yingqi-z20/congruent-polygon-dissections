module
public import Hepta.FreeSlice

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

open Q42

theorem first_lit : ∃ (p : ℂ) (w : Germ M.L p) (g : Iso), M.lit w g 0 := by
  obtain ⟨j,_,hj⟩ := M.free_slice
  by_contra hn
  apply hj 1
  intro p w g
  rw [one_mul]
  have he (d : Circle) : M.q w g d true=M.q w g d false := by
    have hh (b : Bool) : ¬(M.q w g d b=1 ∧ M.q w g d (!b)=0) := by
      intro ht
      apply hn
      refine ⟨p,w,sample g d b,?_⟩
      have hs : sample (sample g d b) 1 false=sample g d b := by
        ext x : 1
        rw [sample_apply,Circle.coe_one,one_mul,swapConj_false]
      have hf : sample (sample g d b) 1 true=sample g d (!b) := by
        ext x : 1
        simp only [sample_apply,Circle.coe_one,one_mul]
        cases b <;> simp
      simpa only [lit,top,bot,pow_zero,q,hs,hf] using ht
    have := M.q_bound w g d false
    have := M.q_bound w g d true
    have hl := hh false
    have hr := hh true
    simp only [Bool.not_false,Bool.not_true] at hl hr
    omega
  simp only [slice,he]

theorem ap_center (hap : M.a*M.b=1) : |M.c| ≤ 1 := by
  obtain ⟨p,w,g,hh⟩ := M.first_lit
  have hv := M.inner_wheel w g hap hh (one_pow M.h)
  have hp (d : Cycle M.h) :
      ‖(M.c:ℂ)+(d.val:ℂ)*(spin g 1 p)‖≤1 :=
    frame_disk (holds_closed _ _ (hv d.val d.property))
  have h₁ := norm_sum_le (univ : Finset (Cycle M.h))
    (fun d => (M.c:ℂ)+(d.val:ℂ)*(spin g 1 p))
  have h₂ := h₁.trans (sum_le_sum fun i _ => hp i)
  have h₃ := cycle_sum (by decide) (show 1<M.h by have := M.nine;omega) (spin g 1 p)
  simp only [pow_one] at h₃
  rw [sum_add_distrib,h₃,add_zero,sum_const,card_univ,Cycle.card,nsmul_eq_mul,norm_mul,
    Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,sum_const,card_univ,Cycle.card,
    nsmul_eq_mul] at h₂
  exact le_of_mul_le_mul_left h₂ (by exact_mod_cast M.F.hpos : (0:ℝ)<M.h)

end Hepta.Mirror.Hub
