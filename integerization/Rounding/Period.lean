module

public import Rounding.CircuitBasic
public import Rounding.Metric

@[expose] public section
/-! Group together all copies of the same edge label at a lattice site.
The shift convention is chosen so that the resulting averages use x+t. -/
noncomputable section
namespace Rounding.Graph
open scoped Classical

variable {V E I : Type} {d : ℕ} (G : Graph V E)

def flux (π : V → Grid d) (kind : E → I) (z : E → ℝ) (x : Grid d) (i : I) : ℝ :=
  ∑' e : E, if π (G.src e) = x ∧ kind e = i then z e else 0

def transport (π : V → Grid d) (kind : E → I) (T : Grid d → I → List (E × Bool))
    (t : Grid d) (e : E) : List (E × Bool) :=
  T (π (G.src e) - t) (kind e)

def liftCost (d B m n : ℕ) : ℝ := ((vol d (B*m) : ℝ) * n) * m

end Rounding.Graph
