module

public import Poly.DirectSixMixed

@[expose] public section

/-! The list of exponents and the finite bilinear test for order sixty. -/

namespace Poly.DirectSix.Series

instance prime181 : Fact (Nat.Prime 181) := ⟨by decide +kernel⟩

def pattern (a : Fin 32) (i : Fin 6) : ℕ :=
  exponents i + 30 * ((a.val >>> i.val) % 2)

def allowed (a : Fin 32) : Prop := a.val < 16 ∨ a.val % 3 ≠ 1

instance (a : Fin 32) : Decidable (allowed a) := by unfold allowed; infer_instance

def tone : Fin 8 → Fin 60 := ![2,14,22,26,34,38,46,58]

abbrev NoPair : Prop :=
  ∀ (a : Fin 32), allowed a → ∀ x y : Fin 6 → ZMod 181,
    x 4 = 0 → x 5 = 0 → y 4 = 0 → y 5 = 0 →
    (∀ j : Fin 8, mix 6 (pattern a) x y (tone j) = 0) →
    (∀ i, x i = 0) ∨ (∀ i, y i = 0)

end Poly.DirectSix.Series
