module
public import Hepta.Dual07Clauses01
public import Hepta.Dual07Clauses05

namespace Hepta.Offset.Dual.S7
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option linter.style.longLine false
def tree0046x0 : Tree 7 := (stop 356811923093413220489380160583751543303446546)
theorem goal0046x0 : Closed 7 ⟨-90112,90112⟩ [(a461.select 1).lo,(a461.select 0).hi,(a461.select 3).hi,(a1221.select 6).lo] :=
  tree0046x0.sound (by decide +kernel)
public theorem piece0046 : Closed 7 ⟨-90112,90112⟩ [(a461.select 1).lo,(a461.select 0).hi,(a461.select 3).hi,(a1221.select 6).lo] :=
  goal0046x0

end Hepta.Offset.Dual.S7
