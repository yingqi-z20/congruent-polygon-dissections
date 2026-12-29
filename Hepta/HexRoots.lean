module
public import Hepta.HexTwo

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hex
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hex) {j k : ℕ}


open Polynomial in
theorem five_coeff (a b c d e : ℂ) (s : Finset ℂ) (hn : 5 < s.card)
    (he : ∀ z ∈ s, a*z + b*z^2 + c*z^3 + d*z^4 + e*z^5=0) :
    a=0 ∧ b=0 ∧ c=0 := by
  let p := Polynomial.C a*Polynomial.X^1 + Polynomial.C b*Polynomial.X^2 + Polynomial.C c*Polynomial.X^3 + Polynomial.C d*Polynomial.X^4 + Polynomial.C e*Polynomial.X^5
  have hz : p=0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p s
    · intro z h
      simpa [p] using he z h
    apply lt_of_le_of_lt _ hn
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n h
    simp only [p,coeff_add,coeff_C_mul,coeff_X_pow]
    split_ifs <;> first | omega | ring
  refine ⟨?_,?_,?_⟩
  · simpa [p,coeff_X_pow] using congrArg (fun q : Polynomial ℂ => q.coeff 1) hz
  · simpa [p,coeff_X_pow] using congrArg (fun q : Polynomial ℂ => q.coeff 2) hz
  · simpa [p,coeff_X_pow] using congrArg (fun q : Polynomial ℂ => q.coeff 3) hz

end Hepta.Mirror.Hex
