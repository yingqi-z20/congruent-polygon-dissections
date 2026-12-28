module
public import Hepta.NoFlat

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}

/-- Either odd or even conjugation convention for the second component. -/
def combine (j : ℕ) (b : Bool) (i : Fin 3) : Circle :=
  if (F.P i).rev then -((swapInv b (F.u i))^j) else F.u i^j

theorem diff_pair (j) (b : Bool) :
    F.component j false - swapConj b (F.component j true) = ∑ i, (F.combine j b i:ℂ) := by
  have hs (f : Fin 3 → ℂ) : swapConj b (∑ i, f i) = ∑ i, swapConj b (f i) := by
    cases b <;> simp
  rw [component,component,hs,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases b <;> cases hr : (F.P i).rev <;>
    simp [combine,hr,← inv_eq_conj (Circle.norm_coe _)]

theorem seven_sum {a b c : Circle} (h : (a:ℂ)+b+c=0) :
    (a:ℂ)^7+(b:ℂ)^7+(c:ℂ)^7=0 := by
  have he := congrArg (fun z : Circle => (z:ℂ)) (cube_eq h)
  have he' := congrArg (fun z : Circle => (z:ℂ)) (cube_eq (x:=a) (y:=c) (z:=b)
    (by rw [add_right_comm];exact h))
  simp only [Circle.coe_pow] at he he'
  have hx (x : ℂ) : x^7 = (x^3)^2*x := by ring
  rw [hx,hx (b:ℂ),hx (c:ℂ),← he,← he',← mul_add,← mul_add,h,mul_zero]

theorem keep_pair {b} (h : F.component j false = swapConj b (F.component j true)) :
    F.component (7*j) false = swapConj b (F.component (7*j) true) := by
  have he (i) : (F.combine (7*j) b i:ℂ) = (F.combine j b i:ℂ)^7 := by
    rw [Nat.mul_comm]
    cases hr : (F.P i).rev <;> simp [combine,hr,pow_mul,(by decide : Odd 7).neg_pow]
  rw [← sub_eq_zero,F.diff_pair,Fin.sum_univ_three] at h ⊢
  simp only [he]
  exact seven_sum h

theorem seventh (ha : F.D.agrees j) : F.D.agrees (7*j) :=
  F.eq_parts.mpr (F.keep_pair (b:=false) (F.eq_parts.mp ha))

theorem agree_at {l : ℕ} (ha : F.D.agrees j) (e : F.h ∣ l) : F.D.agrees (j+l) := by
  have he (b) : F.component (j+l) b = (F.u 0:ℂ)^l * F.component j b := by
    rw [component,component,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    split
    · rw [pow_add,← Circle.coe_pow (F.u i) l,← F.flat.mp e i,Circle.coe_pow,mul_comm]
    simp
  rw [F.eq_parts,he,he,F.eq_parts.mp ha]

end Hepta.Mirror.Frame

