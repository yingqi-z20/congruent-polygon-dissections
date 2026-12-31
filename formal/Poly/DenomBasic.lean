module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.Data.Nat.Squarefree

@[expose] public section

/-! Squarefree denominator control for odd rotations. -/

noncomputable section
namespace Poly.Denom

/-- The product of the distinct prime divisors of `n`. -/
def N (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

def good (n : ℕ) (z : ℂ) : Prop := IsIntegral ℤ ((N n : ℂ) * z^2)

theorem N_squarefree (n : ℕ) : Squarefree (N n) := Nat.squarefree_prod_primeFactors n

end Poly.Denom
