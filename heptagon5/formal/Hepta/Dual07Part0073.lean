module
public import Hepta.Dual07Clauses02
public import Hepta.Dual07Clauses03
public import Hepta.Dual07Clauses04
public import Hepta.Dual07Clauses05

namespace Hepta.Offset.Dual.S7
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option linter.style.longLine false
def tree0073x0 : Tree 7 := (.bisect
(.bisect
(stop 3940251026584778785413371496979696435076719704347165121519847186002675734664539053824500385007424477472497813)
(stop 800913094894477834825953062796741075759422244534249931645770574265055003353661115537614111612702837))
(stop 17056878127235089511354450907229430280604403226178699381255482477155952381316162256816389330720417226930864197))
theorem goal0073x0 : Closed 7 ⟨-90112,90112⟩ [(a1218.select 4).lo,(a1218.select 7).hi,(a1218.select 5).hi,(a1218.select 2).hi,(a1218.select 6).hi,(a1029.select 4).lo,(a966.select 3).lo,(a1130.select 3).lo,(a833.select 3).lo,(a583.select 2).lo,(a1221.select 4).lo,(a1221.select 3).hi,(a1221.select 7).hi,(a1221.select 6).hi] :=
  tree0073x0.sound (by decide +kernel)
public theorem piece0073 : Closed 7 ⟨-90112,90112⟩ [(a1218.select 4).lo,(a1218.select 7).hi,(a1218.select 5).hi,(a1218.select 2).hi,(a1218.select 6).hi,(a1029.select 4).lo,(a966.select 3).lo,(a1130.select 3).lo,(a833.select 3).lo,(a583.select 2).lo,(a1221.select 4).lo,(a1221.select 3).hi,(a1221.select 7).hi,(a1221.select 6).hi] :=
  goal0073x0

end Hepta.Offset.Dual.S7
