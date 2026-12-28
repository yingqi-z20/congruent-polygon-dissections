module
public import Hepta.Dual07Clauses00
public import Hepta.Dual07Clauses01
public import Hepta.Dual07Clauses02
public import Hepta.Dual07Clauses03
public import Hepta.Dual07Clauses05

namespace Hepta.Offset.Dual.S7
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option linter.style.longLine false
def tree0018x0 : Tree 7 := (stop 900251069388780480148980043216770954299734614990777369824607358979)
theorem goal0018x0 : Closed 7 ⟨0,90112⟩ [(a296.select 11).lo,(a296.select 16).hi,(a296.select 1).hi,(a312.select 6).lo,(a226.select 4).lo,(a226.select 5).hi,(a198.select 2).lo,(a204.select 4).lo,(a814.select 1).lo,(a814.select 4).hi,(a1073.select 4).lo,(a26.select 5).lo,(a26.select 4).hi,(a148.select 3).lo,(a148.select 4).hi,(a140.select 4).lo,(a384.select 1).lo,(a469.select 5).lo,(a146.select 3).lo,(a187.select 4).lo,(a461.select 3).lo,(a1221.select 6).lo] :=
  tree0018x0.sound (by decide +kernel)
public theorem piece0018 : Closed 7 ⟨0,90112⟩ [(a296.select 11).lo,(a296.select 16).hi,(a296.select 1).hi,(a312.select 6).lo,(a226.select 4).lo,(a226.select 5).hi,(a198.select 2).lo,(a204.select 4).lo,(a814.select 1).lo,(a814.select 4).hi,(a1073.select 4).lo,(a26.select 5).lo,(a26.select 4).hi,(a148.select 3).lo,(a148.select 4).hi,(a140.select 4).lo,(a384.select 1).lo,(a469.select 5).lo,(a146.select 3).lo,(a187.select 4).lo,(a461.select 3).lo,(a1221.select 6).lo] :=
  goal0018x0

end Hepta.Offset.Dual.S7
