module
public import Hepta.Reframe

@[expose] public section
noncomputable section
namespace Hepta
open Complex Function
open scoped ComplexConjugate

/-- The change of origins can eliminate both components orthogonal to
two distinct reflection axes, without moving the identity translation. -/
theorem two_axes (w d : Circle) (hd : (d:ℂ) ≠ 1) (p q : ℂ) :
    ∃ c : ℂ, mirrorAt w (p+c-mirrorAt w c) = p+c-mirrorAt w c ∧
    (d:ℂ) * mirrorAt w (q+c-d*mirrorAt w c) = q+c-d*mirrorAt w c := by
  let S := mirrorAt w
  let c : ℂ := (d*S q-q-d*(S p-p))/(2*(1-d))
  have h : (c+c) - d*(c+c) = d*S q-q-d*(S p-p) := by
    have he : c * (2*(1-(d:ℂ))) = d*S q-q-d*(S p-p) :=
      div_mul_cancel₀ _ (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hd.symm))
    linear_combination he
  have h' := congrArg (mirrorAt w) h
  simp only [S,map_sub,map_add,mirrorAt_mul,mirrorAt_twice,Circle.coe_inv] at h'
  have hi := Circle.coe_ne_zero d
  have he : (1-(d:ℂ)) * ((c+c)-(S c+S c) - (S p-p)) = 0 := by
    have hm := congrArg (fun z : ℂ => z * (d:ℂ)) h'
    simp only [sub_mul,add_mul,mul_right_comm (d:ℂ)⁻¹ _ (d:ℂ),inv_mul_cancel₀ hi,one_mul] at hm
    dsimp [S] at h ⊢
    linear_combination h + hm
  have hs := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hd.symm)
  refine ⟨c,?_,?_⟩
  · simp only [map_sub,map_add,mirrorAt_twice]
    dsimp [S] at hs
    linear_combination -hs
  · simp only [map_sub,map_add,mirrorAt_mul,mirrorAt_twice,Circle.coe_inv,
      mul_sub,mul_add,mul_inv_cancel_left₀ hi]
    dsimp [S] at h hs
    linear_combination -h - (d:ℂ)*hs

namespace Diagram
variable {m : ℕ} {g : Fin 5 → Placement} {L : Layout 7} (D : Diagram g m)

def basis (b : Bool) (z : ℂ) := (D.origin b:ℂ) * (if b then conj z else z)

theorem basis_onto (b : Bool) : Surjective (D.basis b) := by
  intro x
  let y := x / D.origin b
  refine ⟨if b then conj y else y,?_⟩
  cases b <;> simp [basis,y,mul_div_cancel₀ _ (Circle.coe_ne_zero _)]

theorem basis_act (b i z) :
    ((D.coeff i).val:ℂ) * tilt D.axis ((g i).rev ^^ b) (D.basis b z) =
    (g i).u * (if (g i).rev then conj z else z) := by
  have ha := Circle.coe_ne_zero (D.origin false)
  have hb := Circle.coe_ne_zero (D.origin true)
  cases b <;> cases e : (g i).rev <;>
    simp [basis,tilt,e,coeff_val,axis,mirrorAt_apply,← inv_eq_conj (Circle.norm_coe (D.origin true)),
      ← inv_eq_conj (Circle.norm_coe (D.origin false))] <;> field_simp

theorem vector_ne (hg : L.realizes g) (b x y) : ∃ i, (D.adjusted b x y).t i ≠ 0 := by
  by_contra! hz
  obtain ⟨z,hz'⟩ := D.basis_onto b (-x)
  apply L.no_common_image hg y z
  intro i
  have he := D.basis_act b i z
  rw [hz',map_neg,mul_neg] at he
  rw [Placement.atPt,← he]
  have ht := hz i
  change (g i).t - y - ((D.coeff i).val:ℂ)*tilt D.axis ((g i).rev ^^ b) x = 0 at ht
  linear_combination ht

end Diagram
end Hepta

