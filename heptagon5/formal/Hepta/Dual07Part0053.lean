module
public import Hepta.Dual07Clauses01
public import Hepta.Dual07Clauses05

namespace Hepta.Offset.Dual.S7
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option linter.style.longLine false
def tree0053x0 : Tree 7 := (.fork (a461.select 4)
(stop 1351262411373346871122807603383543470272862938067100069196201975811)
(close a461 [64,48,32,80,0,16]))
theorem goal0053x0 : Closed 7 ⟨-90112,90112⟩ [(a461.select 5).hi,(a461.select 2).hi,(a461.select 1).hi,(a461.select 0).hi,(a461.select 3).hi,(a1221.select 6).lo] :=
  tree0053x0.sound (by decide +kernel)
public theorem piece0053 : Closed 7 ⟨-90112,90112⟩ [(a461.select 5).hi,(a461.select 2).hi,(a461.select 1).hi,(a461.select 0).hi,(a461.select 3).hi,(a1221.select 6).lo] :=
  goal0053x0

end Hepta.Offset.Dual.S7
