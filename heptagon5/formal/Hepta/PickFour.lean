module
public import Hepta.Panel

@[expose] public section
noncomputable section
namespace Hepta.Diagram
open Jet Finset Matrix
open scoped ComplexConjugate
variable {g : Fin 5 → Placement} {m : ℕ} (D : Diagram g m)

def cube (u : Profile m) : Profile m := fun v =>
  ∑ i, D.valAt both i v ^ 3 / 6 * u (D.perm i v)
def quart (u : Profile m) : Profile m := fun v =>
  ∑ i, D.valAt both i v ^ 4 / 24 * u (D.perm i v)

variable [NeZero m]

theorem pick_cube (j) (u : Profile m) :
    pick (j+3) (D.cube u) =
      (6:ℂ)⁻¹ • D.term j 3 0 (pick j u) +
      (2:ℂ)⁻¹ • D.term (j+2) 2 1 (pick (j+2) u) +
      (2:ℂ)⁻¹ • D.term (j+4) 1 2 (pick (j+4) u) +
      (6:ℂ)⁻¹ • D.term (j+6) 0 3 (pick (j+6) u) := by
  funext b
  simp only [pick_apply,cube,mul_sum,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [sum_comm]
  simp only [pick_term,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
  rw [shift_form]
  simp only [pow_succ]
  have hn := xy_ne x
  field_simp
  ring

theorem pick_quart (j) (u : Profile m) :
    pick (j+4) (D.quart u) =
      (24:ℂ)⁻¹ • D.term j 4 0 (pick j u) +
      (6:ℂ)⁻¹ • D.term (j+2) 3 1 (pick (j+2) u) +
      (4:ℂ)⁻¹ • D.term (j+4) 2 2 (pick (j+4) u) +
      (6:ℂ)⁻¹ • D.term (j+6) 1 3 (pick (j+6) u) +
      (24:ℂ)⁻¹ • D.term (j+8) 0 4 (pick (j+8) u) := by
  funext b
  simp only [pick_apply,quart,mul_sum,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [sum_comm]
  simp only [pick_term,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
  rw [shift_form]
  simp only [pow_succ]
  have hn := xy_ne x
  field_simp
  ring

theorem four_coeff {u : Profile m} (h : u ∈ D.stable both) :
    ∃ w y a b : Profile m, D.angular ℂ *ᵥ w + D.derivative both u = 0 ∧
      D.angular ℂ *ᵥ y + D.derivative both w + D.quad both u = 0 ∧
      D.angular ℂ *ᵥ a + D.derivative both y + D.quad both w + D.cube u = 0 ∧
      D.angular ℂ *ᵥ b + D.derivative both a + D.quad both y + D.cube w + D.quart u = 0 := by
  obtain ⟨f,rfl,hf⟩ := D.recurrence both h
  refine ⟨f 1,f 2,f 3,f 4,?_,?_,?_,?_⟩
  all_goals
    funext v
    simp only [Pi.add_apply,angular_apply,derivative,quad,cube,quart,Pi.zero_apply]
  · simpa [sum_range_succ,sum_add_distrib] using hf v 1
  · simpa [sum_range_succ,sum_add_distrib,Nat.factorial] using hf v 2
  · simpa [sum_range_succ,sum_add_distrib,Nat.factorial] using hf v 3
  · simpa [sum_range_succ,sum_add_distrib,Nat.factorial] using hf v 4

end Hepta.Diagram

