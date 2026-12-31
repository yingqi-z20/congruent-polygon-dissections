module

public import Rounding.PatternPath
public import Rounding.PatternStar
public import Rounding.WallBasic

@[expose] public section

/-! Auxiliary current for lifting a paired source and target.
It is supported only at candidate displacements, measured from the
source of the pair. Its total contribution at each endpoint is one. -/
noncomputable section
namespace Rounding.Pattern
open scoped Classical
variable {Γ : AddSubgroup ℂ} {I S T : Type} [Fintype I] (P : Pattern Γ I S T)

structure LocalCurrent (r : Finset Γ) (z : ℂ) (s : S) (t : T) (b : Γ)
    (u : I → Γ → ℤ) : Prop where
  support : ∀ i a, u i a ≠ 0 → a ∈ r ∧ z + (a : ℂ) ∈ P.legal i
  out : ∀ s' a, (∑ i, if P.src i = s' then u i a else 0) =
    if s' = s ∧ a = 0 then 1 else 0
  inp : ∀ t' a, (∑ i, if P.dst i = t' then u i (a - P.v i) else 0) =
    if t' = t ∧ a = b then 1 else 0

structure PairCurrent (D U : Set ℂ) (s : S) (t : T) (b : Γ)
    (u : I → ℂ → ℝ) : Prop where
  tests : ∀ i, Piecewise D (u i)
  integer : ∀ i, ∀ x ∈ D, ∃ k : ℤ, u i x = k
  illegal : ∀ i x, x ∈ D → x ∉ P.legal i → u i x = 0
  out : ∀ s' x, x ∈ D → (∑ i, if P.src i = s' then u i x else 0) =
    if s' = s ∧ x ∈ U then 1 else 0
  inp : ∀ t' y, y ∈ D → (∑ i, if P.dst i = t' then u i (y - (P.v i:ℂ)) else 0) =
    if t' = t ∧ y - (b : ℂ) ∈ U then 1 else 0

end Rounding.Pattern
