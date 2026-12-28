module
public import Hepta.Dual07Clauses00
public import Hepta.Dual07Clauses01
public import Hepta.Dual07Clauses02
public import Hepta.Dual07Clauses05

namespace Hepta.Offset.Dual.S7
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option linter.style.longLine false
def tree0009x0 : Tree 7 := (close a204 [32,16,48,3342345687533652815484201496882026898192381898402789660868494859003561368512158578667636,0,356811923093413220490008644851733345962287106,4189218972093962583650619105020567640356633666690075462358345928163320341843152868933748])
theorem goal0009x0 : Closed 7 ⟨-90112,90112⟩ [(a204.select 4).hi,(a204.select 1).hi,(a204.select 0).hi,(a204.select 2).hi,(a717.select 4).lo,(a26.select 4).lo,(a148.select 3).lo,(a148.select 4).hi,(a140.select 4).lo,(a384.select 1).lo,(a469.select 5).lo,(a146.select 3).lo,(a187.select 4).lo,(a461.select 3).lo,(a1221.select 6).lo] :=
  tree0009x0.sound (by decide +kernel)
public theorem piece0009 : Closed 7 ⟨-90112,90112⟩ [(a204.select 4).hi,(a204.select 1).hi,(a204.select 0).hi,(a204.select 2).hi,(a717.select 4).lo,(a26.select 4).lo,(a148.select 3).lo,(a148.select 4).hi,(a140.select 4).lo,(a384.select 1).lo,(a469.select 5).lo,(a146.select 3).lo,(a187.select 4).lo,(a461.select 3).lo,(a1221.select 6).lo] :=
  goal0009x0

end Hepta.Offset.Dual.S7
