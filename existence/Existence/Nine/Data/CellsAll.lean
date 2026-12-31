module

public import Existence.Nine.Data.Cells.cell0
public import Existence.Nine.Data.Cells.cell1
public import Existence.Nine.Data.Cells.cell2
public import Existence.Nine.Data.Cells.cell3
public import Existence.Nine.Data.Cells.cell4
public import Existence.Nine.Data.Cells.cell5
public import Existence.Nine.Data.Cells.cell6
public import Existence.Nine.Data.Cells.cell7
public import Existence.Nine.Data.Cells.cell8
public import Existence.Nine.Data.Cells.cell9
public import Existence.Nine.Data.Cells.cell10
public import Existence.Nine.Data.Cells.cell11
public import Existence.Nine.Data.Cells.cell12
public import Existence.Nine.Data.Cells.cell13
public import Existence.Nine.Data.Cells.cell14
public import Existence.Nine.Data.Cells.cell15
public import Existence.Nine.Data.Cells.cell16
public import Existence.Nine.Data.Cells.cell17
public import Existence.Nine.Data.Cells.cell18
public import Existence.Nine.Data.Cells.cell19
public import Existence.Nine.Data.Cells.cell20
public import Existence.Nine.Data.Cells.cell21
public import Existence.Nine.Data.Cells.cell22
public import Existence.Nine.Data.Cells.cell23
public import Existence.Nine.Data.Cells.cell24
public import Existence.Nine.Data.Cells.cell25
public import Existence.Nine.Data.Cells.cell26
public import Existence.Nine.Data.Cells.cell27
public import Existence.Nine.Data.Cells.cell28
public import Existence.Nine.Data.Cells.cell29
public import Existence.Nine.Data.Cells.cell30
public import Existence.Nine.Data.Cells.cell31
public import Existence.Nine.Data.Cells.cell32
public import Existence.Nine.Data.Cells.cell33
public import Existence.Nine.Data.Cells.cell34
public import Existence.Nine.Data.Cells.cell35
public import Existence.Nine.Data.Cells.cell36
public import Existence.Nine.Data.Cells.cell37
public import Existence.Nine.Data.Cells.cell38
public import Existence.Nine.Data.Cells.cell39
public import Existence.Nine.Data.Cells.cell40
public import Existence.Nine.Data.Cells.cell41

@[expose] public section

namespace Existence.Nine.Data
open Existence.Nine.Table

/-- Blocks of the chamber validation: `(lo, n)` pairs. -/
def cellBlocks : List (Nat × Nat) := [(0, 256), (256, 256), (512, 256), (768, 256), (1024, 256), (1280, 256), (1536, 256), (1792, 256), (2048, 256), (2304, 256), (2560, 256), (2816, 256), (3072, 256), (3328, 256), (3584, 256), (3840, 256), (4096, 256), (4352, 256), (4608, 256), (4864, 256), (5120, 256), (5376, 256), (5632, 256), (5888, 256), (6144, 256), (6400, 256), (6656, 256), (6912, 256), (7168, 256), (7424, 256), (7680, 256), (7936, 256), (8192, 256), (8448, 256), (8704, 256), (8960, 256), (9216, 256), (9472, 256), (9728, 256), (9984, 256), (10240, 256), (10496, 26)]

theorem cellBlocksOk : ∀ b ∈ cellBlocks, cellsOK 24576 TabV TabW b.1 b.2 = true := by
  intro b hb
  simp only [cellBlocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cellsOk0
  · exact cellsOk1
  · exact cellsOk2
  · exact cellsOk3
  · exact cellsOk4
  · exact cellsOk5
  · exact cellsOk6
  · exact cellsOk7
  · exact cellsOk8
  · exact cellsOk9
  · exact cellsOk10
  · exact cellsOk11
  · exact cellsOk12
  · exact cellsOk13
  · exact cellsOk14
  · exact cellsOk15
  · exact cellsOk16
  · exact cellsOk17
  · exact cellsOk18
  · exact cellsOk19
  · exact cellsOk20
  · exact cellsOk21
  · exact cellsOk22
  · exact cellsOk23
  · exact cellsOk24
  · exact cellsOk25
  · exact cellsOk26
  · exact cellsOk27
  · exact cellsOk28
  · exact cellsOk29
  · exact cellsOk30
  · exact cellsOk31
  · exact cellsOk32
  · exact cellsOk33
  · exact cellsOk34
  · exact cellsOk35
  · exact cellsOk36
  · exact cellsOk37
  · exact cellsOk38
  · exact cellsOk39
  · exact cellsOk40
  · exact cellsOk41

end Existence.Nine.Data
