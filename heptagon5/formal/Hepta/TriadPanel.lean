module
public import Hepta.TriadModel

@[expose] public section
noncomputable section
namespace Hepta.Triad
open Complex Jet
open scoped ComplexConjugate


namespace Model
variable (M : Model)

theorem axis : M.diagram.axis = 1 := one_mul _

theorem xy_coeff (i : Fin 5) : xy (M.diagram.coeff i) = ((M.g i).u:ℂ) := by
  rw [xy,Diagram.coeff_val,diagram,div_one]

theorem trans (i : Fin 5) : M.diagram.trans false i = (M.g i).t := by
  simp [Diagram.trans,Diagram.row,Placement.vec,vect]

theorem wave (j : ℕ) : ((M.ω:ℂ)^2)^j = ((M.ω:ℂ)^j)^2 := by
  rw [← pow_mul,← pow_mul,Nat.mul_comm]

def A (j : ℕ) : ℂ := 1 + (M.a:ℂ)^j * (1+(M.ω:ℂ)^j+((M.ω:ℂ)^j)^2)

theorem block (j : ℕ) : M.diagram.panel j 0 0 = ⟨M.A j,1⟩ := by
  simp only [Diagram.panel,Diagram.panelSum,xy_coeff,pow_zero,mul_one,Fin.sum_univ_succ]
  congr 1 <;> simp [g,Circle.coe_mul,Circle.coe_pow,mul_pow,M.wave,A]; ring

theorem coeff (j : ℕ) : (M.ω:ℂ)^j = (M.ω:ℂ)^(j%3) :=
  (pow_mod_eq M.root.pow_eq_one _).symm

theorem uniform {j : ℕ} (hj : j%3 = 0) : M.A j = 1+3*(M.a:ℂ)^j := by
  rw [A,M.coeff j,hj,pow_zero]; ring

theorem split {j : ℕ} (hj : j%3 ≠ 0) : M.A j = 1 := by
  have h : 1+(M.ω:ℂ)^j+((M.ω:ℂ)^j)^2=0 := by
    rw [M.coeff j]
    rcases (by omega : j%3=1 ∨ j%3=2) with he|he
    · rw [he,pow_one]; linear_combination M.cube
    · rw [he,← pow_mul,show 2*2=3+1 by decide,pow_succ _ 3,M.root.pow_eq_one,one_mul]
      linear_combination M.cube
  rw [A,h,mul_zero,add_zero]

theorem direct {j : ℕ} (hj : j%3=1) :
    M.diagram.panel j 1 0 = ⟨M.T+(M.a:ℂ)^j*M.B,0⟩ := by
  have h : (M.ω:ℂ)^j = M.ω := by rw [M.coeff j,hj,pow_one]
  simp only [Diagram.panel,Diagram.panelSum,xy_coeff,trans,Fin.sum_univ_succ]
  congr 1 <;> simp [g,Circle.coe_mul,Circle.coe_pow,mul_pow,M.wave,h,B]; ring

theorem inverse {j : ℕ} (hj : j%3=2) :
    M.diagram.panel j 0 1 = ⟨conj M.T+(M.a:ℂ)^j*conj M.B,0⟩ := by
  have h : (M.ω:ℂ)^j = conj (M.ω:ℂ) := by rw [M.coeff j,hj,M.rev]
  simp only [Diagram.panel,Diagram.panelSum,xy_coeff,trans,Fin.sum_univ_succ]
  congr 1 <;> simp [g,Circle.coe_mul,Circle.coe_pow,mul_pow,M.wave,h,B]; ring

theorem plain {j : ℕ} (hj : j%3=0) : (M.diagram.panel j 0 0).det ≠ 0 := by
  rw [M.block j,Panel.det,M.uniform hj]
  intro he
  have hh : ‖1+3*(M.a:ℂ)^j‖ = 1 := by
    rw [map_one,mul_one,mul_conj',sub_eq_zero] at he
    have ht : ‖1+3*(M.a:ℂ)^j‖^2=1 := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_one,Complex.ofReal_pow]
      exact he
    nlinarith [norm_nonneg (1+3*(M.a:ℂ)^j)]
  have h := norm_sub_le (1+3*(M.a:ℂ)^j) 1
  rw [add_sub_cancel_left,norm_mul,M.norm,hh,Complex.norm_ofNat,norm_one] at h
  norm_num at h

end Model
end Hepta.Triad
