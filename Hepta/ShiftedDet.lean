module
public import Hepta.TameIndex

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}

def component (j : ℕ) (b : Bool) :=
  ∑ i : Fin 3, if (F.P i).rev=b then (F.u i:ℂ)^j else 0

theorem parts (j) (b : Bool) :
    swapConj b (F.D.sumAt j b) = 1 + F.component j b := by
  have e (a : Placement) : swapConj b (if a.rev=b then (a.u:ℂ)^j else 0) =
      if a.rev=b then (a.alignedU:ℂ)^j else 0 := by
    cases b <;> cases h : a.rev <;>
      simp [Placement.alignedU,h,← inv_eq_conj (Circle.norm_coe _)]
  have hs (f : Fin 5 → ℂ) : swapConj b (∑ i, f i) = ∑ i, swapConj b (f i) := by
    cases b <;> simp
  simp only [Diagram.sumAt,part,F.values,sum_filter,hs,e]
  unfold g
  rw [pack_sum (fun a => if a.rev=b then (a.alignedU:ℂ)^j else 0) F.P]
  cases b <;> simp [component,u,one,flip,Placement.alignedU]

theorem eq_parts : F.D.agrees j ↔ F.component j false = F.component j true := by
  have h₀ := F.parts j false
  have h₁ := F.parts j true
  rw [swapConj_false] at h₀
  rw [swapConj_true] at h₁
  rw [Diagram.agrees,h₀,h₁,add_right_inj]

def bal (x y : ℂ) := (1+x)*(1+conj x) = (1+y)*(1+conj y)

theorem singular : F.D.Sing j ↔ bal (F.component j false) (F.component j true) := by
  have e (a : ℂ) : (1+conj a) = conj (1+a) := by rw [map_add,map_one]
  rw [F.D.sing_iff,bal,e,e (F.component j true),← F.parts,← F.parts]
  simp [mul_comm]

/-- The two components may be rescaled by a common unit. If their difference
is nonzero the singular determinant has at most one other allowed scale. -/
theorem rescale {x y : ℂ} (hx : bal x y) (hne : x ≠ y) (z : Circle)
    (hz : bal (z*x) (z*y)) :
    (z:ℂ) = 1 ∨ (z:ℂ) = conj (x-y)/(x-y) := by
  rw [bal,map_mul,map_mul,← inv_eq_conj (Circle.norm_coe z)] at hz
  have e : ((z:ℂ)-1)*((z:ℂ)*(x-y)-conj (x-y))=0 := by
    have hn := Circle.coe_ne_zero z
    rw [map_sub]
    unfold bal at hx
    field_simp at hz
    linear_combination hz - (z:ℂ) * hx
  rw [mul_eq_zero,sub_eq_zero,sub_eq_zero,← eq_div_iff (sub_ne_zero.mpr hne)] at e
  exact e

end Hepta.Mirror.Frame

