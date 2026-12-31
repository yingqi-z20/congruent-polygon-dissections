module

public import Poly.HexStripObstruction
public import Poly.OctBoundary

@[expose] public section

/-! The geometric side of the noncommutative obstruction. All
additional information needed from any putative counterexample is a
word over the three offsets and an outer side length 2 modulo 4. -/

namespace Poly.HexStrip
open Rows

theorem StripDissection.odd_word {k : ℕ} (h : StripDissection 8 k) (hk : ¬8 ∣ k) :
    ∃ (w : List Dir) (N : ℕ), Profile w ∧ N % 4 = 2 ∧
      ∀ {G : Type} [Group G] (g z : Dir → G), Relations g z w → squareWord g N := by
  obtain ⟨m,R,D,⟨O⟩⟩ := h.octagon_word hk
  exact ⟨O.word,D.M,O.profile,O.side,fun g z h => O.outer_word g z h⟩

end Poly.HexStrip
