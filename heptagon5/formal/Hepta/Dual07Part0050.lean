module
public import Hepta.Dual07Clauses01
public import Hepta.Dual07Clauses02
public import Hepta.Dual07Clauses05

namespace Hepta.Offset.Dual.S7
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option linter.style.longLine false
def tree0050x0 : Tree 7 := (close a432 [201562924062585502975767914681251696501317634,1684996666304596128524028372243028882396318193909936305012022693891,1684996666304596128523882125358521775249953103304876886410974027779,171774963610974539733828180417610819441532339572989742447908085763,88125267346376267511589423583622184474501122,16,0])
theorem goal0050x0 : Closed 7 ⟨-90112,90112⟩ [(a432.select 6).hi,(a432.select 5).hi,(a612.select 4).lo,(a461.select 2).lo,(a461.select 1).hi,(a461.select 0).hi,(a461.select 3).hi,(a1221.select 6).lo] :=
  tree0050x0.sound (by decide +kernel)
public theorem piece0050 : Closed 7 ⟨-90112,90112⟩ [(a432.select 6).hi,(a432.select 5).hi,(a612.select 4).lo,(a461.select 2).lo,(a461.select 1).hi,(a461.select 0).hi,(a461.select 3).hi,(a1221.select 6).lo] :=
  goal0050x0

end Hepta.Offset.Dual.S7
