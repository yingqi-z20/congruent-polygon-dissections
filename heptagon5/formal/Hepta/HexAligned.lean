module
public import Hepta.HexRoots
public import Hepta.HexGcd

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hex
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hex) {j k : ℕ}


/-- The two outer translates of every relative-order-six solution must agree.
    No restriction on the total angular period beyond those implied by a tiling. -/
theorem equal : M.A=M.B := by
  classical
  by_contra ne
  let c := M.C / M.d
  let u := (M.u:ℂ)
  have hd := M.dn ne
  have hc : c*M.d=M.C := div_mul_cancel₀ _ hd
  apply cannot c u (Circle.coe_ne_zero M.u) M.hm
  apply five_coeff _ _ _ (e2 c u*u^2) (e1 c u*u^4) (M.active.image M.phaseAt)
  · rw [card_image_of_injective _ M.distinct]
    exact lt_of_lt_of_le (by decide : 5<8) (M.eight (M.mixed ne))
  intro z hz
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
  have he := M.need ne hi
  rw [← hc,expand_test] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hd)

end Hepta.Mirror.Hex
