module
public import Hepta.MirrorFrame

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}

theorem cube_eq {x y z : Circle} (h : (x:ℂ)+y+z=0) : x^3=y^3 := by
  have hc : ((x:ℂ)+y) * conj (x+y:ℂ) = 1 := by
    rw [eq_neg_of_add_eq_zero_left h,map_neg,neg_mul_neg,← inv_eq_conj (Circle.norm_coe z),
      mul_inv_cancel₀ (Circle.coe_ne_zero _)]
  rw [map_add,← inv_eq_conj (Circle.norm_coe x),← inv_eq_conj (Circle.norm_coe y)] at hc
  have h₀ := Circle.coe_ne_zero x
  have h₁ := Circle.coe_ne_zero y
  field_simp at hc
  have hh : (x:ℂ)^2 + (x:ℂ)*y + (y:ℂ)^2 = 0 := by linear_combination hc
  apply Circle.ext
  rw [Circle.coe_pow,Circle.coe_pow]
  linear_combination ((x:ℂ)-y)*hh

def v (j : ℕ) (i : Fin 3) := Gr.phase j (F.P i)

theorem square_phase (j i) : (F.v j i)^2 = F.u i ^ (j*2) := by
  cases hr : (F.P i).rev <;> simp [v,phase,hr,u,Placement.alignedU,pow_mul]

theorem difference (j) :
    F.D.sumAt j false - conj (F.D.sumAt j true) = ∑ i : Fin 3, (F.v j i:ℂ) := by
  have e (a : Placement) :
      (if a.rev = false then (a.u:ℂ)^j else 0) -
      conj (if a.rev = true then (a.u:ℂ)^j else 0) = (phase j a:ℂ) := by
    cases h : a.rev <;> simp [phase,h,← inv_eq_conj (Circle.norm_coe _)]
  simp only [Diagram.sumAt,F.values,part,sum_filter,map_sum,← sum_sub_distrib,e]
  unfold g
  rw [pack_sum (fun a => (phase j a:ℂ)) F.P]
  simp [one,flip,v,phase]

theorem triangle : F.D.agrees j ↔
    (F.v j 0:ℂ)+F.v j 1+F.v j 2=0 := by
  rw [Diagram.agrees,← sub_eq_zero,F.difference,Fin.sum_univ_three,add_assoc]

theorem six (a : F.D.agrees j) : F.h ∣ j*6 := by
  have e := F.triangle.mp a
  have he (i) : F.v j 0 ^ 3 = F.v j i ^ 3 := by
    fin_cases i
    · rfl
    · exact cube_eq e
    exact cube_eq (z:=F.v j 1) (by change (F.v j 0:ℂ)+F.v j 2+F.v j 1=0; rwa [add_right_comm])
  apply F.flat.mpr
  intro i
  have he' := congrArg (· ^ 2) (he i)
  simp only [pow_right_comm _ 3 2,F.square_phase,← pow_mul,Nat.mul_assoc] at he'
  exact he'

theorem apart (a : F.D.agrees j) : ¬F.h ∣ j*2 := by
  intro d
  have he := F.flat.mp d 1
  rw [← F.square_phase,← F.square_phase] at he
  exact (by decide : ¬3 ∣ 2) (triangle_three (F.triangle.mp a) he)

end Hepta.Mirror.Frame

