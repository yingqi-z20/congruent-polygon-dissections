module

public import Poly.HexGridExact

@[expose] public section

/-! Exact base boards and the three recurrences from
`hexagon/squares.zh.md`. The finite proofs check the given poses by
kernel reduction. There is no numerical tolerance and no external oracle. -/

namespace Poly.HexGrid

def base2 : Fin (2^2) → Pose :=
  ![⟨0,-2,0⟩, ⟨1,2,0⟩, ⟨2,-1,2⟩, ⟨3,1,-2⟩]

theorem base2_covers : Cover 2 prot base2 := by
  apply cover_of_chart
  decide +kernel

def base7 : Fin (7^2) → Pose :=
  ![⟨0,3,-6⟩, ⟨0,2,-6⟩, ⟨0,1,-6⟩, ⟨1,-3,6⟩, ⟨1,-1,2⟩, ⟨1,-2,2⟩,
    ⟨1,-1,6⟩, ⟨1,-2,6⟩, ⟨2,0,-3⟩, ⟨2,-1,3⟩, ⟨2,-6,1⟩, ⟨2,-5,0⟩,
    ⟨2,-4,-1⟩, ⟨2,-7,2⟩, ⟨3,7,-2⟩, ⟨3,0,3⟩, ⟨3,4,1⟩, ⟨3,5,0⟩,
    ⟨3,6,-1⟩, ⟨4,5,-5⟩, ⟨4,1,2⟩, ⟨4,5,-7⟩, ⟨4,5,-6⟩, ⟨5,-2,4⟩,
    ⟨5,-5,5⟩, ⟨5,-1,-2⟩, ⟨5,-5,6⟩, ⟨5,-5,7⟩, ⟨6,-6,4⟩, ⟨6,1,1⟩,
    ⟨6,1,2⟩, ⟨6,-6,3⟩, ⟨7,6,-3⟩, ⟨7,6,-4⟩, ⟨8,3,3⟩, ⟨8,0,-1⟩,
    ⟨8,1,-2⟩, ⟨8,4,-4⟩, ⟨8,2,-3⟩, ⟨9,-3,-3⟩, ⟨10,3,-2⟩, ⟨10,2,5⟩,
    ⟨10,1,5⟩, ⟨10,4,0⟩, ⟨10,-3,2⟩, ⟨11,-1,-5⟩, ⟨11,-4,0⟩, ⟨11,-2,-5⟩,
    ⟨11,3,-2⟩]

theorem base7_covers : Cover 7 prot base7 := by
  apply cover_of_chart
  decide +kernel

/-- The alternative six-cell piece Q used only for the direct 16-piece board. -/
def alt : Fin 6 → Site := ![(1,1), (1,4), (2,-1), (2,2), (4,-2), (4,1)]

def base4 : Fin (4^2) → Pose :=
  ![⟨0,-4,0⟩, ⟨1,4,0⟩, ⟨2,-2,2⟩, ⟨2,1,2⟩, ⟨2,1,-2⟩, ⟨3,1,0⟩,
    ⟨3,4,-4⟩, ⟨3,-1,-2⟩, ⟨6,0,4⟩, ⟨6,-3,4⟩, ⟨6,2,0⟩, ⟨7,-1,2⟩,
    ⟨7,0,-4⟩, ⟨7,1,-2⟩, ⟨10,1,-2⟩, ⟨11,-4,2⟩]

theorem base4_covers : Cover 4 alt base4 := by
  apply cover_of_chart
  decide +kernel

theorem board_four :
    ∃ e : Fin (4^2) × Fin 6 ≃ {p : Site // board 4 p},
      ∀ i j, (e (i,j)).val = act (base4 i) (alt j) :=
  base4_covers.exact

theorem board_zero : ∃ f, Cover 0 prot f := by
  refine ⟨fun _ => ⟨0,0,0⟩, ?_⟩
  intro p hp
  obtain ⟨i,_⟩ := chart_surj hp
  exact Fin.elim0 i.2.2.1

/-- The three chains start at 0, 2 and 7 and add 3 at each step. -/
theorem cover_all (s : ℕ) (h1 : s ≠ 1) (h4 : s ≠ 4) : ∃ f, Cover s prot f := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    have cases : s = 0 ∨ s = 2 ∨ s = 7 ∨ ∃ n, s = n+3 ∧ n ≠ 1 ∧ n ≠ 4 := by
      by_cases h : s = 0 ∨ s = 2 ∨ s = 7
      · omega
      · exact Or.inr (Or.inr (Or.inr ⟨s-3, by omega, by omega, by omega⟩))
    rcases cases with rfl | rfl | rfl | ⟨n,rfl,hn1,hn4⟩
    · exact board_zero
    · exact ⟨base2, base2_covers⟩
    · exact ⟨base7, base7_covers⟩
    · obtain ⟨f,hf⟩ := ih n (by omega) hn1 hn4
      exact add_shell hf

/-- The six labelled triangles of each piece map bijectively onto all cells.
The exceptional count 16 and its multiples can instead be obtained by
subdividing each of the four pieces on the board of side 2. -/
theorem grid (s : ℕ) (hs : 2 ≤ s) (h4 : s ≠ 4) :
    ∃ (f : Fin (s^2) → Pose) (e : Fin (s^2) × Fin 6 ≃ {p : Site // board s p}),
      ∀ i j, (e (i,j)).val = act (f i) (prot j) := by
  obtain ⟨f,hf⟩ := cover_all s (by omega) h4
  exact ⟨f,hf.exact⟩

end Poly.HexGrid
