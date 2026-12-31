module

public import Rounding.Atlas
public import Rounding.Packet

@[expose] public section
/-! A local witness on any finite query suffices. The summands need never
be chosen simultaneously on different connected components or in different charts. -/
noncomputable section
namespace Rounding
open scoped Classical
variable {V E : Type} {d B : ℕ} {G : Graph V E}

def Atlas.Local (A : Atlas G d B) (R : ℕ) (M : ℝ) (z : E → ℝ) : Prop :=
  ∀ (c : V) (s : Finset E), ∃ (S : Finset E) (w : E → ℝ),
    s ⊆ S ∧ G.Packed S (A.π c) R M w ∧ ∀ e ∈ s, w e = z e

/-- Unchanged divergence at every vertex. -/
def Atlas.Conserved (A : Atlas G d B) (z : E → ℝ) : Prop :=
  ∀ v : V, ∑ e ∈ A.star v, z e *
    ((if G.src e = v then (1:ℝ) else 0) - (if G.dst e = v then 1 else 0)) = 0

end Rounding
