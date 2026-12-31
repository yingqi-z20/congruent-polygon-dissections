module

public import Rounding.Basic

@[expose] public section

/-! Core cuts are measured by reference edges, counted with multiplicity.
Each crossing edge contributes once, in either orientation. -/

noncomputable section
namespace Rounding.Graph
open scoped Classical

variable {V E : Type} (G : Graph V E)

def Cross (U : Set V) (e : E) : Prop := ¬ (G.src e ∈ U ↔ G.dst e ∈ U)

def Expansion (q : Finset V) (a : Finset E) (K : ℝ) : Prop :=
  ∀ U : Set V, ((min (q.filter (· ∈ U)).card (q.filter (· ∉ U)).card : ℕ) : ℝ) ≤
    K * (a.filter (G.Cross U)).card

/-- Factor in the inverse expansion bound, before multiplying by the side length. -/
def cutFactor (B d : ℕ) : ℕ := 2 * B^2 * (2*B^2+1)^d * 2^d

end Rounding.Graph
