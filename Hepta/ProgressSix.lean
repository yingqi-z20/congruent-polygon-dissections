module
public import Hepta.Progression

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

open Q42 Filter
variable (hap : M.a*M.b=1)

include hap

theorem cascade (hk : M.lit w g k) :
    M.lit w g (k+6) ∧
    (M.rev=false → M.lit w g (k+3)) ∧
    (M.rev=false → M.bot w g (k+1)=1 ∨ M.bot w g (k+2)=1) ∧
    (M.rev=true → M.lit w g (k+1) ∨ M.lit w g (k+5)) ∧
    M.taken w g (k+1) = 1 ∧ M.taken w g (k+2) = 1 ∧ M.taken w g (k+3) = 1 ∧
    M.taken w g (k+4) = 1 ∧ M.taken w g (k+5) = 1 := by
  have h₀ := M.line w g hap k
  have h₁ := M.line w g hap (k+1)
  have h₂ := M.line w g hap (k+2)
  have h₃ := M.line w g hap (k+3)
  have h₄ := M.line w g hap (k+4)
  unfold lit at hk ⊢
  cases hr : M.rev <;>
    simp only [hr,Bool.false_eq_true,ite_false,ite_true,reduceCtorEq,forall_const,
      false_implies,true_and,Nat.add_assoc k,Nat.reduceAdd] at h₀ h₁ h₂ h₃ h₄ ⊢ <;> omega

theorem repeat_six (hk : M.lit w g k) (n : ℕ) : M.lit w g (k+6*n) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact (M.cascade w g hap ih).1

theorem repeat_three (hr : M.rev=false) (hk : M.lit w g k) (n : ℕ) :
    M.lit w g (k+3*n) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact (M.cascade w g hap ih).2.1 hr

theorem all_taken (hk : M.lit w g 0) (k : ℕ) : M.taken w g k=1 := by
  have h := M.repeat_six w g hap hk (k/6)
  rw [zero_add] at h
  obtain ⟨_,_,_,_,h₁,h₂,h₃,h₄,h₅⟩ := M.cascade w g hap h
  have h₀ := M.at_lit w g h
  rw [show k=6*(k/6)+k%6 by omega]
  have he := Nat.mod_lt k (by decide : 0<6)
  interval_cases k%6 <;> assumption

end Hepta.Mirror.Hub

