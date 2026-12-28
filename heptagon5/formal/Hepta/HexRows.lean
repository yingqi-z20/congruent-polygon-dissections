module
public import Hepta.HexFit

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hex
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hex) {j k : ℕ}


open WeightMoment

theorem plain_coeff (i) : xy (M.D.coeff i) = ((M.g i).u:ℂ) := by
  simp [D,xy,Diagram.coeff,normCoeffs]

theorem phase (b i) : xy (M.D.freq b i)=swapConj b (M.g i).u := by
  cases b
  · rw [Diagram.freq,ite_eq_right (by decide),M.plain_coeff]; rfl
  rw [Diagram.freq,ite_eq_left rfl,show xy (M.D.coeff i)⁻¹ = conj (xy (M.D.coeff i))
      by rw [xy_conj]; rfl,M.plain_coeff]
  rfl

theorem shift (b i) : M.D.trans b i=swapConj b (M.g i).t := by
  cases b <;> simp [Diagram.trans,Diagram.row,M.axis,Placement.vec,vect]

def trace (n j : ℕ) := M.A^n*(M.r:ℂ)^j+M.B^n*(conj (M.r:ℂ))^j
def trace' (n j : ℕ) := M.A^n*(conj (M.r:ℂ))^j+M.B^n*(M.r:ℂ)^j

def shared (j p q : ℕ) (v : Duo) :=
  (M.u:ℂ)^j*M.a^p*conj M.a^q*v false + (conj (M.u:ℂ))^j*conj M.a^p*M.a^q*v true

theorem row (j p q) (v : Duo) :
    M.D.term j p q v false = M.shared j p q v + M.trace (p+q) j * v false +
      if M.rev then conj M.C^p*M.C^q*v true else M.C^p*conj M.C^q*v false := by
  rw [Diagram.term,Fin.sum_univ_five]
  simp only [M.phase,M.shift]
  cases hx : M.rev <;>
    simp [g,shared,hx,trace,M.realA,M.realB,pow_add,inv_eq_conj (Circle.norm_coe _)] <;> ring

theorem row' (j p q) (v : Duo) :
    M.D.term j p q v true = M.shared j p q v + M.trace' (p+q) j * v true +
      if M.rev then M.C^p*conj M.C^q*v false else conj M.C^p*M.C^q*v true := by
  rw [Diagram.term,Fin.sum_univ_five]
  simp only [M.phase,M.shift]
  cases hx : M.rev <;>
    simp [g,shared,hx,trace',M.realA,M.realB,pow_add,inv_eq_conj (Circle.norm_coe _)] <;> ring

structure Start (j : ℕ) (v w y : Duo) : Prop where
  zero : M.D.term j 0 0 v = duo 1 1
  one : M.D.term (j+1) 0 0 w + M.D.term j 1 0 v = 0
  two : M.D.term (j+2) 0 0 y + M.D.term (j+1) 1 0 w +
    (2:ℂ)⁻¹ • M.D.term j 2 0 v = 0

theorem step (i j v b) : WeightMoment.value (M.g i) j v b =
    xy (M.D.freq b i)^j*v (b ^^ (M.g i).rev) := by rw [M.phase];rfl

theorem fire (hj : j=0 ∨ 7∣j ∧ Odd j) : ∃ v w y, M.Start j v w y := by
  have ht : Second M.g j := by
    rcases hj with rfl|⟨hd,ho⟩
    · exact area_second M.fit
    · exact edge_second M.realizes hd ho
  obtain ⟨v,w,y,h₀,h₁,h₂⟩ := ht
  refine ⟨v,w,y,?_,?_,?_⟩
  · funext b
    simpa [Diagram.term,M.step,duo] using h₀ b
  · funext b
    simp only [Pi.add_apply,Diagram.term,← sum_add_distrib,Pi.zero_apply,← h₁ b]
    refine sum_congr rfl fun i _ => ?_
    simp only [M.step,M.shift,pow_zero,pow_one]
    ring
  · funext b
    simp only [Pi.add_apply,Pi.smul_apply,Diagram.term,Pi.zero_apply,smul_eq_mul,
      mul_sum,← sum_add_distrib]
    rw [← h₂ b]
    refine sum_congr rfl fun i _ => ?_
    simp only [M.step,M.shift,pow_zero,pow_one]
    ring

end Hepta.Mirror.Hex

