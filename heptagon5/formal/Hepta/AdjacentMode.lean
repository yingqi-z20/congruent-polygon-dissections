module
public import Hepta.AdjacentEdge
public import Hepta.Promote

@[expose] public section
noncomputable section
namespace Hepta.Diagram
open Complex Jet
open scoped ComplexConjugate

open Finset Gr WeightMoment Rot
variable {L : Layout 7} {g : Fin 5 → Placement} {m j k : ℕ} (D : Diagram g m)

theorem plain_panel (j) :
    D.base j = ⟨D.sumAt j false,D.sumAt j true⟩ := by
  simp [base,panel,panelSum,sumAt,part,Finset.sum_filter,xy,values]

theorem sing_base (j) : D.Sing j ↔ (D.base j).det = 0 := by
  rw [sing_iff,plain_panel,Panel.det,sub_eq_zero]

/-- Compatibility of the singular block with a nonzero symmetric forcing term. -/
def agrees (j : ℕ) := D.sumAt j false = conj (D.sumAt j true)

theorem accepts (hd : D.Sing j) {c : ℂ} (hc : c ≠ 0) (v : Duo)
    (e : (D.base j).act v = duo c c) : D.agrees j := by
  have h := (D.base j).cancel ((D.sing_base j).mp hd) v
  rw [e,Panel.left_apply,plain_panel,duo_true,duo_false,← sub_mul] at h
  have h' := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hc)
  simpa [agrees] using congrArg (starRingEnd ℂ) h'

theorem in_phase (hu : ∀ b, D.origin b = 1) (j v b) :
    (D.base j).act v b = ∑ i, WeightMoment.value (g i) j v b := by
  have ha : D.axis = 1 := by rw [axis,hu,hu,mul_one]
  rw [base,← D.as_panel ha,term]
  refine sum_congr rfl fun i _ => ?_
  have hxy : xy (D.coeff i) = ((g i).u:ℂ) := by rw [xy,coeff_val,hu,div_one]
  have hinv (x : Cycle m) : xy x⁻¹ = (xy x)⁻¹ := rfl
  cases b <;> simp [freq,hinv,hxy,inv_eq_conj (Circle.norm_coe _),WeightMoment.value,alpha]

theorem odd_match (hu : ∀ b, D.origin b = 1) (hg : L.realizes g) (hd : D.Sing j)
    (h : 7 ∣ j) (ho : Odd j) : D.agrees j := by
  apply D.accepts hd (mul_ne_zero r_ne (show (14:ℂ) ≠ 0 by norm_num)) (WeightMoment.coeff L 1 j)
  funext b
  rw [D.in_phase hu,eval_first hg,rhs_first h ho]
  cases b <;> rfl

theorem even_match (hu : ∀ b, D.origin b = 1) (hg : L.realizes g) (hd : D.Sing (j+1))
    (h : 7 ∣ j+1) (ho : Even (j+1)) (hp : ¬ D.Sing j) : D.agrees (j+1) := by
  have hz : WeightMoment.coeff L 1 j = 0 := by
    apply (D.base j).eq_zero (mt (D.sing_base j).mpr hp)
    funext b
    rw [D.in_phase hu,eval_first hg,rhs_off (show ¬7 ∣ j by omega),Pi.zero_apply]
  have hc : (root 7)^2-1 ≠ 0 := sub_ne_zero.mpr (mt
    ((root_primitive (by decide : 0 < 7)).pow_eq_one_iff_dvd 2).mp (by decide))
  apply D.accepts hd (mul_ne_zero hc (show (14:ℂ) ≠ 0 by norm_num))
    (WeightMoment.coeff L 2 (j+1))
  funext b
  rw [D.in_phase hu]
  have hh := eval_second hg j b
  rw [hz,rhs_even h ho] at hh
  cases b <;> simpa [WeightMoment.value] using hh

end Hepta.Diagram

