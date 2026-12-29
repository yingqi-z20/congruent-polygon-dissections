module
public import Hepta.Triple28
public import Hepta.Centers

@[expose] public section
noncomputable section
namespace Hepta
open Num Gr Function Finset

variable {m : ℕ} {g : Fin 5 → Placement} {b : Bool}

theorem label_equiv {i j k u v : Fin 5}
    (hs : part g b = {i,j,k}) (ht : part g (!b) = {u,v}) :
    ∃ e : Equiv.Perm (Fin 5), e 0 = i ∧ e 1 = j ∧ e 2 = k ∧ e 3 = u ∧ e 4 = v := by
  let e : Fin 5 → Fin 5 := ![i,j,k,u,v]
  have sur : Surjective e := by
    intro y
    have he : y ∈ part g b ∨ y ∈ part g (!b) := by
      cases b <;> cases h : (g y).rev <;> simp [h]
    rw [hs,ht] at he
    simp only [mem_insert,mem_singleton] at he
    rcases he with (rfl|rfl|rfl)|(rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
  exact ⟨Equiv.ofBijective e ⟨Finite.injective_iff_surjective.mpr sur,sur⟩,rfl,rfl,rfl,rfl,rfl⟩

theorem cycle_ext {x y : Cycle m} (h : (x.val:ℂ) = (y.val:ℂ)) : x = y :=
  Subtype.ext (Circle.ext h)

namespace Diagram
variable (D : Diagram g m)

theorem reanchor {i u : Fin 5} (hi : (g i).rev = b) (hu : (g u).rev = !b) :
    ∃ D' : Diagram g m,
      (∀ j, (g j).rev = b → D'.values j = D.values j / D.values i) ∧
      (∀ j, (g j).rev = !b → D'.values j = D.values j / D.values u) := by
  let a := fun c => if c = b then (g i).u else (g u).u
  have he : HasPeriod g m := D.has_period (fun _ j _ k _ => (D.val_pow j).trans (D.val_pow k).symm)
  have hh (j) : Gr.normCoeffs g a j ^ m = 1 := by
    rw [Gr.normCoeffs,div_pow,div_eq_one]
    dsimp only [a]
    split
    · next e => exact he j i (e.trans hi.symm)
    · next e =>
      apply he
      rw [hu]
      cases b <;> cases hj : (g j).rev <;> simp_all only [Bool.not_true,Bool.not_false,not_true_eq_false]
  refine ⟨⟨a,hh⟩,fun j hj => ?_,fun j hj => ?_⟩
  · simp only [values,coeff_val,a,hi,hj,ite_true,Circle.coe_div]
    field_simp
  · have hn : (!b) ≠ b := by cases b <;> decide
    simp only [values,coeff_val,a,hu,hj,ite_eq_right hn,Circle.coe_div]
    field_simp

end Diagram

namespace Q28

structure Angles (g : Fin 5 → Placement) (b : Bool) (D : Diagram g 28) where
  e : Equiv.Perm (Fin 5)
  first : (g (e 0)).rev = b
  second : (g (e 1)).rev = b
  third : (g (e 2)).rev = b
  fourth : (g (e 3)).rev = !b
  fifth : (g (e 4)).rev = !b
  first_dir : D.coeff (e 0) = 1
  fourth_dir : D.coeff (e 3) = 1
  third_dir : D.coeff (e 2) = D.coeff (e 1) ^ 3
  seven : IsPrimitiveRoot (D.values (e 1)) 7
  quarter : D.values (e 4) ^ 2 = -1

theorem labels {D : Diagram g 28} (h : D.Peak b 1) :
    ∃ D' : Diagram g 28, Nonempty (Angles g b D') := by
  have hf : raise D.values 1 = D.values := by funext i; exact pow_one _
  rw [Diagram.Peak,hf] at h
  obtain ⟨i,j,k,hs,hr,hk⟩ := triple_order h.size h.seven h.value
  obtain ⟨u,v,huv,ht⟩ := card_eq_two.mp h.two
  obtain ⟨e,ei,ej,ek,eu,ev⟩ := label_equiv hs ht
  have hi : (g i).rev = b := mem_part.mp (by simp [hs])
  have hj : (g j).rev = b := mem_part.mp (by simp [hs])
  have hl : (g k).rev = b := mem_part.mp (by simp [hs])
  have hu : (g u).rev = !b := mem_part.mp (by simp [ht])
  have hv : (g v).rev = !b := mem_part.mp (by simp [ht])
  obtain ⟨D',h₁,h₂⟩ := D.reanchor hi hu
  refine ⟨D',⟨⟨e,ei.symm ▸ hi,ej.symm ▸ hj,ek.symm ▸ hl,eu.symm ▸ hu,ev.symm ▸ hv,?_,?_,?_,?_,?_⟩⟩⟩
  · rw [ei]
    apply cycle_ext
    change D'.values i = _
    rw [h₁ i hi,div_self (Num.nonzero (by decide) (D.val_pow i)),Subgroup.coe_one,Circle.coe_one]
  · rw [eu]
    apply cycle_ext
    change D'.values u = _
    rw [h₂ u hu,div_self (Num.nonzero (by decide) (D.val_pow u)),Subgroup.coe_one,Circle.coe_one]
  · rw [ek,ej]
    apply cycle_ext
    rw [Subgroup.coe_pow,Circle.coe_pow]
    change D'.values k = D'.values j ^ 3
    rw [h₁ k hl,h₁ j hj,hk]
  · rw [ej,h₁ j hj]
    exact hr
  · rw [ev,h₂ v hv]
    exact h.cross v (mem_part.mpr hv) u (mem_part.mpr hu) huv.symm

end Q28
end Hepta

