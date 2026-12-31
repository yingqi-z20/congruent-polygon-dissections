module

public import Poly.HexPlaneClassification
public import Poly.HexPlanePair
public import Poly.HexPlaneParallelMul
public import Poly.HexPlaneShell
public import Poly.HexPlaneFourBoundary

@[expose] public section

/-! Main entry for hexagon constructions and parallelogram obstructions. -/

namespace Poly

variable {p r : ℕ}

theorem ParallelDissection.prime_lower_bound (e : ParallelDissection 6 p r)
    (hp : p.Prime) (h : 3 < p) : 3 ≤ r := by
  by_cases hr : r = 2
  · subst r
    exact (hexagon_parallel_two_impossible hp h e).elim
  obtain ⟨D,⟨H⟩⟩ := e
  obtain ⟨k,hk,hb,_⟩ := H.lengths D hp h
  omega

/-- The restrictions are specific to their respective geometric models.
A prime number of pieces in the unrestricted dissection problem is not
excluded. -/
theorem hexagon_prime_piece_restrictions (hp : p.Prime) (h : 3 < p) :
    (¬ TwoDissection p) ∧ (¬ ParallelDissection 6 p 2) ∧
    (∀ r, ParallelDissection 6 p r → 3 ≤ r) ∧
    (∀ r, ParaDissection p r → 12 ≤ r) :=
  ⟨hexagon_two_impossible hp h,hexagon_parallel_two_impossible hp h,
    fun _ e => e.prime_lower_bound hp h,fun _ e => e.prime_lower_bound hp h⟩

end Poly
