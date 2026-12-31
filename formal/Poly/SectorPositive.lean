module

public import Poly.SectorPositiveOdd
public import Poly.SectorPositiveBoards

@[expose] public section

/-! Positive cases of the real-shift sector model of
`even6/sector/README.md`. Every fragment stays in its designated sector
under each real translation, before the optional mirror and rotation. -/

namespace Poly.Lift

variable {n k d : ℕ}

/-- The stride-two board handles even d, the two half-layers handle odd d. -/
theorem model_two_three (hd : 2 ≤ d) : Model (2*d) (3*d) := by
  rcases Nat.even_or_odd d with ⟨a,e⟩|ho
  · rw [show 2*d = 2*(2*a) by omega,show 3*d = 6*a by omega]
    exact TriBoards.sector_model (.inr rfl) (by omega)
  · exact odd_half (by obtain ⟨r,h⟩ := ho; omega) ho

/-- Two intermediate ratios and the stride-one board at ratio three. -/
theorem even_ratios (hn : 4 ≤ n) (he : Even n)
    (h : 2*k = 3*n ∨ 3*k = 5*n ∨ k = 3*n) : Model n k := by
  obtain ⟨d,hd⟩ := he
  rcases h with h|h|h
  · rw [show n = 2*d by omega,show k = 3*d by omega]
    exact model_two_three (by omega)
  · let a := n/6
    rw [show n = 6*a by unfold a; omega,show k = 10*a by unfold a; omega]
    exact Boards.sector_model (by omega)
  · rw [show n = 1*(2*d) by omega,show k = 6*d by omega]
    exact TriBoards.sector_model (.inl rfl) (by omega)

/-- Sufficiency in the open interval between n and 2n. -/
theorem model_of_ratios (hn : 4 ≤ n) (he : Even n)
    (h : 2*k = 3*n ∨ 3*k = 5*n) : Model n k :=
  even_ratios hn he (h.imp_right Or.inl)

end Poly.Lift
