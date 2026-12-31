module

public import Rounding.EnergyBasic
public import Rounding.Transit

/-! Linear measurements of displacement in translated lattice boxes.
The optimization uses only core edges, while the final estimate concerns
the full displacement. -/

@[expose] public section
noncomputable section
namespace Rounding
open scoped Classical

def tests (d N r : ℕ) : Finset (Grid d × Fin d) :=
  (box (0 : Grid d) (N+r)) ×ˢ (Finset.univ : Finset (Fin d))

namespace Graph
variable {V E : Type} {d : ℕ} (G : Graph V E)

def fullMeasure (π : V → Grid d) (r : ℕ) (i : Grid d × Fin d) (e : E) : ℝ :=
  if π (G.src e) ∈ box i.1 r then
    (π (G.dst e) i.2 : ℝ) - (π (G.src e) i.2 : ℝ) else 0

def measure (q : Finset V) (π : V → Grid d) (r : ℕ) (i : Grid d × Fin d) (e : E) : ℝ :=
  if G.inner q e then G.fullMeasure π r i e else 0

theorem moment_full (s : Finset E) (π : V → Grid d) (r : ℕ) (z : E → ℝ)
    (x : Grid d) (j : Fin d) :
    G.moment s π r z x j = H s (G.fullMeasure π r) (x,j) z := by
  simp only [moment, H, fullMeasure, mul_ite, mul_zero]

theorem moment_sub_measure (s : Finset E) (q : Finset V) (π : V → Grid d) (r : ℕ)
    (z : E → ℝ) (i : Grid d × Fin d) :
    G.moment s π r z i.1 i.2 - H s (G.measure q π r) i z =
      H (s.filter fun e => ¬ G.inner q e) (G.fullMeasure π r) i z := by
  rw [moment_full]
  simp only [H, ← Finset.sum_sub_distrib, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : G.inner q e <;> simp [measure, he]

end Graph
end Rounding
