module

public import Existence.Nine.Data.TabV
public import Existence.Nine.Data.TabW

@[expose] public section

namespace Existence.Nine.Data
open Existence.Nine.Table

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cellsOk40 : cellsOK 24576 TabV TabW 10240 256 = true := by
  decide +kernel

end Existence.Nine.Data
