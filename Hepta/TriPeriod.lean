module
public import Hepta.SimpleSpectrum

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}

def unified : Prop := ∀ i, (F.P i).rev = (F.P 0).rev
instance : Decidable F.unified := by unfold unified; infer_instance
def d := if F.unified then 3 else 6
def r := F.h / F.d

theorem choices : F.d=3 ∨ F.d=6 := by unfold d;split <;> simp
theorem dpos : 0 < F.d := by have := F.choices;omega

theorem cube_phase (j i) :
    F.v j i ^ 3 = if (F.P i).rev then -(F.u i^(j*3)) else F.u i^(j*3) := by
  cases h : (F.P i).rev <;> simp [v,phase,h,u,Placement.alignedU,pow_mul,(by decide : Odd 3).neg_pow]

theorem common_cube (ha : F.D.agrees j) (i) : F.v j 0^3 = F.v j i^3 := by
  have e := F.triangle.mp ha
  fin_cases i
  · rfl
  · exact cube_eq e
  exact cube_eq (z:=F.v j 1) (by change (F.v j 0:ℂ)+F.v j 2+F.v j 1=0; rwa [add_right_comm])

theorem thirds (ha : F.D.agrees j) : F.h ∣ j*3 ↔ F.unified := by
  rw [F.flat]
  constructor
  · intro he i
    have h := F.common_cube ha i
    rw [F.cube_phase,F.cube_phase,he i] at h
    have hw : -(F.u i^(j*3)) ≠ F.u i^(j*3) := by
      intro hx
      have hy := congrArg (fun u : Circle => (u:ℂ)) hx
      simp only [Circle.coe_neg] at hy
      exact Circle.coe_ne_zero (F.u i^(j*3)) (by linear_combination -hy/2)
    cases h₀ : (F.P 0).rev <;> cases hi : (F.P i).rev <;>
      simp_all only [Bool.false_eq_true,ite_false,ite_true,Ne.symm hw]
  · intro he i
    have h := F.common_cube ha i
    rw [F.cube_phase,F.cube_phase,he i] at h
    cases h₀ : (F.P 0).rev <;> simpa [h₀] using h

theorem char_order (ha : F.D.agrees j) : atOrder F.h j = F.d := by
  have hd := (at_dvd F.hpos).mpr (F.six ha)
  have hn : ¬atOrder F.h j ∣ 2 := mt (at_dvd F.hpos).mp (F.apart ha)
  have ht : atOrder F.h j ∣ 3 ↔ F.unified := (at_dvd F.hpos).trans (F.thirds ha)
  have e : ∀ i : Fin 7, i.val ∣ 6 → ¬i.val ∣ 2 → i.val=(if i.val ∣ 3 then 3 else 6) :=
    by decide +kernel
  simp only [d,← ht]
  exact e ⟨_,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd hn

theorem dh : F.d ∣ F.h := by
  obtain ⟨j,hj⟩ := F.force_triangle
  rw [← F.char_order hj]
  exact at_period F.hpos j

theorem frequency_period : F.h = F.r * F.d := (Nat.div_mul_cancel F.dh).symm

theorem rpos : 0 < F.r := Nat.div_pos (Nat.le_of_dvd F.hpos F.dh) F.dpos

end Hepta.Mirror.Frame

