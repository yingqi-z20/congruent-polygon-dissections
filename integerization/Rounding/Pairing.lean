module

public import Rounding.LayerAction
public import Rounding.RouteData

@[expose] public section
/-! Piecewise pairing of orbit representatives. The source of each
pair has already been moved in its layer so its target differs by a translation. -/
noncomputable section
namespace Rounding.Pattern.Symmetry
open scoped Classical
variable {Γ : AddSubgroup ℂ} {I S T H : Type} [Group H]
    [MulAction H I] [MulAction H S] [MulAction H T]
    {D : Set ℂ} {P : Pattern Γ I S T}

structure Pairing (sym : P.Symmetry H D) (J : Type) where
  s : J → S
  t : J → T
  b : J → Γ
  U : J → Set ℂ
  tests : ∀ j, Piecewise D (fun x => x ∈ U j)
  ends : ∀ j x, x ∈ D → x ∈ U j → x ∈ P.source (s j) ∧ x + (b j:ℂ) ∈ P.target (t j)
  out : ∀ s' x, x ∈ D → x ∈ P.source s' →
    ∃! q : J × H, s' = q.2 • s q.1 ∧ sym.move q.2⁻¹ (.inl s') x ∈ U q.1
  inp : ∀ t' y, y ∈ D → y ∈ P.target t' →
    ∃! q : J × H, t' = q.2 • t q.1 ∧ sym.move q.2⁻¹ (.inr t') y - (b q.1:ℂ) ∈ U q.1

end Rounding.Pattern.Symmetry
