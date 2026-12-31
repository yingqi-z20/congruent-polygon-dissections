module

public import Poly.BoardsPack
public import Poly.BoardsTurn

@[expose] public section

/-! The two five-cell boards give 45 × 5 × 2 = 450 closed triangles
in each sector. -/

noncomputable section
namespace Poly.Boards
open Set Hepta

abbrev Slot := Role × Bool
abbrev Label := GroupId × Slot

variable {n : ℕ}

def atom (hn : 3 ≤ n) (i : Fin n) (g : Label) : Set ℂ :=
  Mesh.tile 15 hn i ((block g.1).key g.2.1) g.2.2

theorem atom_cell (hn : 3 ≤ n) (i : Fin n) (g : Label) :
    Cell (atom hn i g) := Mesh.tile_cell 15 hn i _ _

theorem atom_tiling (hn : 3 ≤ n) (i : Fin n) : Tiling (sec n i) (atom hn i) :=
  Mesh.atom_tiling 15 _ packed hn i

theorem grid_tiling (hn : 3 ≤ n) :
    Tiling (frame n 1) (fun p : Fin n × Label => atom hn p.1 p.2) :=
  Mesh.grid_tiling 15 _ packed hn

end Poly.Boards
