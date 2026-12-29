module
public import Hepta.ProgressOuter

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

def dark (j : ℕ) := M.top w g j=0 ∧ M.bot w g j=1

theorem repeat_dark (hr : M.rev=false) (hk : M.dark w g k) (n : ℕ) :
    M.dark w g (k+3*n) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    let t := k+3*n
    have h₁ := M.line w g hap t
    have h₂ := M.line w g hap (t+1)
    change M.dark _ _ t at ih
    change M.dark _ _ (t+3)
    unfold dark at ih ⊢
    simp only [hr,ite_false,Bool.false_eq_true,Nat.add_assoc t,Nat.reduceAdd] at h₁ h₂
    omega

theorem reverse_class (hr : M.rev=false) (hk : M.lit w g 0) :
    ∃ l, (l=1 ∨ l=2) ∧ ∀ d : Circle, d^(M.h/3)=1 → M.q w g (d*M.a^l) true=1 := by
  have hb := (M.cascade w g hap hk).2.2.1 hr
  have he : M.top w g 1=0 ∧ M.top w g 2=0 := by
    obtain ⟨h₁,h₂,_⟩ := M.line w g hap 0
    have ha := hk.1
    rw [hr,ite_eq_right (by decide),zero_add,zero_add] at h₂
    rw [zero_add] at h₁
    omega
  obtain ⟨l,hl,hw⟩ : ∃ l, (l=1 ∨ l=2) ∧ M.dark w g l := by
    rcases hb with h|h
    · exact ⟨1,.inl rfl,he.1,h⟩
    exact ⟨2,.inr rfl,he.2,h⟩
  refine ⟨l,hl,fun d hd => ?_⟩
  have hs := M.nine
  obtain ⟨n,_,rfl⟩ := of_primitive (by omega : 0<M.h/3)
    ((M.generator hap).pow_of_dvd (by decide : 3≠0) M.three) hd
  rw [← pow_mul,← pow_add,Nat.add_comm (3*n)]
  exact (M.repeat_dark w g hap hr hw n).2

end Hepta.Mirror.Hub

