module
public import Hepta.Labels
public import Hepta.Waves28

@[expose] public section
noncomputable section
namespace Hepta.Q28
open Function

structure Standard (P : Frame 28) where
  e : Equiv.Perm (Fin 5)
  r : Cycle 28
  d : Cycle 28
  first : P.rev (e 0) = false
  second : P.rev (e 1) = false
  third : P.rev (e 2) = false
  fourth : P.rev (e 3) = true
  fifth : P.rev (e 4) = true
  dir0 : P.dir (e 0) = 1
  dir1 : P.dir (e 1) = r
  dir2 : P.dir (e 2) = r^3
  dir3 : P.dir (e 3) = 1
  dir4 : P.dir (e 4) = d
  seven : IsPrimitiveRoot (r.val:ℂ) 7
  quarter : (d.val:ℂ) ^ 2 = -1
  start : P.shift (e 0) = 0
  axis0 : P.refl (P.shift (e 3)) = P.shift (e 3)
  axis1 : P.spin d (P.refl (P.shift (e 4))) = P.shift (e 4)
  moves : ∃ i, P.t i ≠ 0
  bound : P.lower

variable {g : Fin 5 → Placement} {b : Bool} {D : Diagram g 28} {L : Layout 7}

theorem Angles.standard (a : Angles g b D) (hg : L.realizes g) :
    ∃ P : Frame 28, Nonempty (Standard P) := by
  let d := D.coeff (a.e 4)
  have hd : (d.val:ℂ) ≠ 1 := by
    have h : (d.val:ℂ)^2 = -1 := a.quarter
    intro e
    rw [e] at h
    norm_num at h
  let o := (g (a.e 0)).t
  let p := (g (a.e 3)).t - o
  let q := (g (a.e 4)).t - o
  obtain ⟨x,hx,hy⟩ := two_axes D.axis d.val hd p q
  let P := D.adjusted b x (o-x)
  have hz (i) : P.t i = ((g i).t - o)+x - ((P.dir i).val:ℂ)*tilt P.axis (P.rev i) x := by
    rw [show P.t i = (g i).t - (o-x) - P.linear i x from rfl,Frame.linear]
    abel
  have h₀ : P.rev (a.e 0) = false := by simp [P,Diagram.adjusted,a.first]
  have h₁ : P.rev (a.e 1) = false := by simp [P,Diagram.adjusted,a.second]
  have h₂ : P.rev (a.e 2) = false := by simp [P,Diagram.adjusted,a.third]
  have h₃ : P.rev (a.e 3) = true := by simp [P,Diagram.adjusted,a.fourth]
  have h₄ : P.rev (a.e 4) = true := by simp [P,Diagram.adjusted,a.fifth]
  have ht : P.dir (a.e 0) = 1 := a.first_dir
  have hu : P.dir (a.e 3) = 1 := a.fourth_dir
  refine ⟨P,⟨⟨a.e,D.coeff (a.e 1),d,h₀,h₁,h₂,h₃,h₄,ht,rfl,a.third_dir,hu,rfl,
    a.seven,a.quarter,?_,?_,?_,D.vector_ne hg _ _ _,D.lower_adjusted hg (by decide) _ _ _⟩⟩⟩
  · apply Subtype.ext
    simp [hz,ht,h₀,tilt,o]
  · apply Subtype.ext
    rw [P.refl_val,P.shift_val,hz,h₃,hu,Subgroup.coe_one,Circle.coe_one,one_mul]
    exact hx
  · apply Subtype.ext
    rw [P.spin_val,P.refl_val,P.shift_val,hz,h₄]
    exact hy

theorem standard_of_order (L : Layout 7) (hu : L.turnOrder = 28) :
    ∃ P : Frame 28, Nonempty (Standard P) := by
  obtain ⟨g,hg,he⟩ := L.exact_form
  have hp : HasPeriod g 28 := (Layout.period_iff he).mp (hu ▸ L.period_order)
  obtain ⟨D,hc⟩ := Diagram.centered_of hg hp
  obtain ⟨_,hs⟩ := Gr.larger hg
  obtain ⟨D',⟨a⟩⟩ := labels (D.no_third hg he hu (by decide) hc hs).2
  exact a.standard hg

end Hepta.Q28

