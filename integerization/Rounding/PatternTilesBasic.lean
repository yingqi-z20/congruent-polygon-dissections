module

public import Rounding.Pattern

@[expose] public section

/-! Selection of one incoming and one outgoing label at all generic points. -/

noncomputable section
namespace Rounding.Pattern
variable {Γ : AddSubgroup ℂ} {I S T : Type} (P : Pattern Γ I S T)

structure Matched (D : Set ℂ) (selected : I → ℂ → Prop) : Prop where
  legal : ∀ i x, x ∈ D → selected i x → x ∈ P.legal i
  outgoing : ∀ s, ∀ x ∈ P.source s ∩ D, ∃! i, P.src i = s ∧ selected i x
  incoming : ∀ t, ∀ y ∈ P.target t ∩ D, ∃! i, P.dst i = t ∧ selected i (y - (P.v i : ℂ))

end Rounding.Pattern
