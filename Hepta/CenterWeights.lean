module
public import Hepta.BeamOrigin

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}

open Pencil

variable {s : ℕ} {u w y : ℕ → Duo}

theorem signed_next (s i) : (F.v (s+1) i:ℂ) = (F.v s i:ℂ)*F.u i := by
  cases hr : (F.P i).rev <;> simp [v,phase,u,Placement.alignedU,hr,pow_succ]

theorem signed_prev (hs : 1≤s) (i) :
    (F.v (s-1) i:ℂ) = (F.v s i:ℂ)*conj (F.u i:ℂ) := by
  have e := F.signed_next (s-1) i
  rw [Nat.sub_add_cancel hs] at e
  rw [e,← inv_eq_conj (Circle.norm_coe _),mul_inv_cancel_right₀ (Circle.coe_ne_zero _)]

theorem mean1 (s) (y : ℂ) :
    ∑ i, (F.v s i:ℂ)*(F.t i + F.u i*y) = F.delta (s+1) 0 0*y + F.delta s 1 0 := by
  simp only [F.delta_sum,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [F.signed_next]
  ring

theorem mean2 (hs : 1 ≤ s) (x : ℂ) :
    ∑ i, (F.v s i:ℂ)*(conj (F.t i) + conj (F.u i:ℂ)*x) =
      F.delta (s-1) 0 0*x + F.delta s 0 1 := by
  simp only [F.delta_sum,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [F.signed_prev hs]
  ring

theorem mean12 (hs : 1 ≤ s) (ha : F.D.agrees s) (x y : ℂ) :
    ∑ i, (F.v s i:ℂ)*((F.t i + F.u i*y)*(conj (F.t i) + conj (F.u i:ℂ)*x)) =
    F.delta (s-1) 1 0*x + F.delta (s+1) 0 1*y + F.delta s 1 1 := by
  conv_rhs => rw [← add_zero (_+_),← mul_zero (x*y),← F.signed_mean ha]
  simp only [F.delta_sum,sum_mul,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [F.signed_prev hs,F.signed_next]
  have h : (F.u i:ℂ)*conj (F.u i:ℂ) = 1 := by
    rw [← inv_eq_conj (Circle.norm_coe _),mul_inv_cancel₀ (Circle.coe_ne_zero _)]
  linear_combination (F.v s i:ℂ)*x*y*h

/-- Translation of each aligned placement has the same output centre C
and the same input offset A. -/
def Common (C A : ℂ) := ∀ i, F.t i = C + F.u i * A

theorem center_of_pencil (hh : 6 < F.h) (ha : F.D.agrees s) (hf : F.Full s) :
    ∃ C A, F.Common C A := by
  have hs : 1 ≤ s := le_trans (by decide) (F.away hh ha)
  obtain ⟨x,y,e₁,e₂,e₃⟩ := F.start hh ha hf
  rcases constant_factor (fun i => (F.v s i:ℂ)) (fun i => F.t i + F.u i*y)
    (fun i => conj (F.t i)+conj (F.u i:ℂ)*x) (fun _ => Circle.coe_ne_zero _)
    (F.signed_mean ha) ((F.mean1 s y).trans e₂) ((F.mean2 hs x).trans e₁)
    ((F.mean12 hs ha x y).trans e₃) with ⟨c,hc⟩|⟨c,hc⟩
  · exact ⟨c,-y,fun i => by linear_combination hc i⟩
  refine ⟨conj c,-conj x,fun i => ?_⟩
  have h := congrArg (starRingEnd ℂ) (hc i)
  simp only [map_add,map_mul,starRingEnd_self_apply] at h
  linear_combination h

theorem common (hh : 6 < F.h) (hm : F.m≠84) : ∃ C A, F.Common C A := by
  obtain ⟨s,ha,hf⟩ := F.large_pencil hh hm
  exact F.center_of_pencil hh ha hf

end Hepta.Mirror.Frame

