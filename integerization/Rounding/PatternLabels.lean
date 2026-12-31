module

public import Rounding.Pattern

@[expose] public section
noncomputable section
namespace Rounding.Pattern
variable {Γ : AddSubgroup ℂ} {I S T : Type} {B C : ℕ}

def labels (P : Pattern Γ I S T) (z : ℂ) (col : S ⊕ T → ℂ → Fin C)
    (port : I → ℂ → Fin B) : Labels (P.V z) (P.E z) B C where
  temp x := col x.val.1 (z + (x.val.2 : ℂ))
  port e := port e.val.1 (z + (e.val.2 : ℂ))

end Rounding.Pattern
