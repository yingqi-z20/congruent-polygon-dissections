module

public import Rounding.ExchangeSeries

@[expose] public section

/-! Replacing each edge by a path between relocated endpoints changes a
bounded conserved flow by a sum of bounded closed walks. This is the
single-translation step of the exact matching argument. -/

noncomputable section
namespace Rounding.Graph
open scoped Classical

variable {V E : Type} {d B k : ℕ} {G : Graph V E} {M : ℝ} {z : E → ℝ}

/-- Follow the original edge and the connector at its destination, then
traverse the replacement and the source connector in reverse. All
occurrences count towards congestion, including immediate reversals. -/
theorem exchange (A : Atlas G d B) (hz : A.Conserved z) (hm : 0 ≤ M) (hb : ∀ e, |z e| ≤ M)
    (P : V → V) (K : V → List (E × Bool)) (T : E → List (E × Bool))
    (hK : ∀ v, G.Trip v (P v) (K v) ∧ (K v).length ≤ k)
    (hT : ∀ e, G.Trip (P (G.src e)) (P (G.dst e)) (T e) ∧ (T e).length ≤ k) :
    G.CircuitSum (1+k+k+k) (exchangeCharge B d k M) (z - moved z T) := by
  refine ⟨E, Exchange.excursion G K T, z, ?_, Exchange.signed hz hK hT,
    Exchange.charge A hm hb (Exchange.closed hK hT)⟩
  intro e
  obtain ⟨hp, hl⟩ := Exchange.closed hK hT e
  exact ⟨⟨G.src e, hp⟩, hl⟩

end Rounding.Graph
