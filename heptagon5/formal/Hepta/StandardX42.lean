module
public import Hepta.WavesX42

@[expose] public section
noncomputable section
namespace Hepta.X42
open Q42

structure Standard (P : Frame 42) where
  e : Equiv.Perm (Fin 5)
  z : Cycle 42
  first : P.rev (e 0) = false
  second : P.rev (e 1) = false
  third : P.rev (e 2) = false
  fourth : P.rev (e 3) = true
  fifth : P.rev (e 4) = true
  dir0 : P.dir (e 0) = 1
  dir1 : P.dir (e 1) = z
  dir2 : P.dir (e 2) = z^13
  dir3 : P.dir (e 3) = 1
  dir4 : P.dir (e 4) = z^3
  prim : IsPrimitiveRoot (z.val:ℂ) 42
  start : P.shift (e 0) = 0
  next : P.shift (e 1) = 0
  moves : ∃ i, P.t i ≠ 0
  bound : P.lower

variable {g : Fin 5 → Placement} {b : Bool} {D : Diagram g 42} {L : Layout 7}
  {n : Names g b false} {z : ℂ}

theorem standard (v : Spelling n D z ⟨1,13,3⟩) (hg : L.realizes g) :
    ∃ P : Frame 42, Nonempty (Standard P) := by
  let Z := D.coeff (n.e 1)
  have hZ : (Z.val:ℂ) = z := (show (Z.val:ℂ) = z^1 from v.val 1).trans (pow_one z)
  let o := (g (n.e 0)).t
  let x := ((g (n.e 1)).t-o)/(z-1)
  let P := D.adjusted b x (o-x)
  have hz (i) : P.t i = ((g i).t - o)+x - ((P.dir i).val:ℂ)*tilt P.axis (P.rev i) x := by
    rw [show P.t i = (g i).t - (o-x) - P.linear i x from rfl,Frame.linear]
    abel
  have h₀ : P.rev (n.e 0) = false := by simp [P,Diagram.adjusted,n.first]
  have h₁ : P.rev (n.e 1) = false := by simp [P,Diagram.adjusted,n.second]
  have h₂ : P.rev (n.e 2) = false := by simp [P,Diagram.adjusted,n.third]
  have h₃ : P.rev (n.e 3) = true := by simp [P,Diagram.adjusted,n.fourth]
  have h₄ : P.rev (n.e 4) = true := by simp [P,Diagram.adjusted,n.fifth]
  have ht : P.dir (n.e 0) = 1 := cycle_ext (by
    rw [Subgroup.coe_one,Circle.coe_one]
    exact (v.val 0).trans (pow_zero z))
  have hv : P.dir (n.e 1) = Z := rfl
  refine ⟨P,⟨⟨n.e,Z,h₀,h₁,h₂,h₃,h₄,ht,hv,?_,?_,?_,hZ.symm ▸ v.prim,?_,?_,
    D.vector_ne hg _ _ _,D.lower_adjusted hg (by decide) _ _ _⟩⟩⟩
  · apply cycle_ext
    rw [Subgroup.coe_pow,Circle.coe_pow,hZ]
    exact v.val 2
  · apply cycle_ext
    rw [Subgroup.coe_one,Circle.coe_one]
    exact (v.val 3).trans (pow_zero z)
  · apply cycle_ext
    rw [Subgroup.coe_pow,Circle.coe_pow,hZ]
    exact v.val 4
  · apply Subtype.ext
    simp [hz,ht,h₀,tilt,o]
  · apply Subtype.ext
    rw [P.shift_val,hz,hv,hZ,h₁]
    change (g (n.e 1)).t-o+x-z*x = 0
    have he := mul_div_cancel₀ ((g (n.e 1)).t-o) (sub_ne_zero.mpr (v.prim.ne_one (by decide)))
    change (z-1)*x = _ at he
    linear_combination -he

end Hepta.X42
