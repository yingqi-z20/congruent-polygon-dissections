module
public import Hepta.Dual07Clauses02
public import Hepta.Dual07Clauses03
public import Hepta.Dual07Clauses04
public import Hepta.Dual07Clauses05

namespace Hepta.Offset.Dual.S7
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option linter.style.longLine false
def tree0071x0 : Tree 7 := (.bisect
(.bisect
(.bisect
(stop 1700268844083070774867010492272178383536082491282718637800436238987381491275047064816669099921043511092088949)
(stop 1180538788740231619515481141292949175181975149717755728980939439047668417582954649672677719153875311872024693))
(stop 271070876878697245914740162310487840646987434264068673006191281440717678080812652576244869202276469))
(stop 5868873333602766506305892535941635536656156559345654589163029135445744353963301900158048109160639514956091509))
theorem goal0071x0 : Closed 7 ⟨-90112,90112⟩ [(a1218.select 5).lo,(a1218.select 2).hi,(a1218.select 6).hi,(a1029.select 4).lo,(a966.select 3).lo,(a1130.select 3).lo,(a833.select 3).lo,(a583.select 2).lo,(a1221.select 4).lo,(a1221.select 3).hi,(a1221.select 7).hi,(a1221.select 6).hi] :=
  tree0071x0.sound (by decide +kernel)
public theorem piece0071 : Closed 7 ⟨-90112,90112⟩ [(a1218.select 5).lo,(a1218.select 2).hi,(a1218.select 6).hi,(a1029.select 4).lo,(a966.select 3).lo,(a1130.select 3).lo,(a833.select 3).lo,(a583.select 2).lo,(a1221.select 4).lo,(a1221.select 3).hi,(a1221.select 7).hi,(a1221.select 6).hi] :=
  goal0071x0

end Hepta.Offset.Dual.S7
