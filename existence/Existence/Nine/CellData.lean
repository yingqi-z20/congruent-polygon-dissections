module

public import Existence.Nine.Cells
public import Existence.Nine.Data.CellsAll

/-! All 10,522 ordinary chambers, including the final short block. -/

@[expose] public section
namespace Existence.Nine
open Data

theorem cells_ok (c : ℕ) (hc : c < 10522) :
    Table.cellOK 24576 (TabV c) (TabW c) = true :=
  cell_of_blocks (lo := 0) (by decide +kernel) cellBlocksOk (Nat.zero_le c) hc

end Existence.Nine
