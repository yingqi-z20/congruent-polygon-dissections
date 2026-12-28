module
public import Hepta.Dual07Clauses02
public import Hepta.Dual07Clauses03
public import Hepta.Dual07Clauses04
public import Hepta.Dual07Clauses05

namespace Hepta.Offset.Dual.S7
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option linter.style.longLine false
def tree0072x0 : Tree 7 := (.bisect
(.bisect
(stop 3940251026584778785402576623418433594425364046558037965766148767070456127060288479121335477020717436220481669)
(stop 800913094884210060879754112026456145096797368170957537692285566998809985923607758620083459446251653))
(stop 17056878127235089511346493735446873694329915425211683550898888011817694449101340621839943145425996669247283333))
theorem goal0072x0 : Closed 7 ⟨-90112,90112⟩ [(a1218.select 7).lo,(a1218.select 5).hi,(a1218.select 2).hi,(a1218.select 6).hi,(a1029.select 4).lo,(a966.select 3).lo,(a1130.select 3).lo,(a833.select 3).lo,(a583.select 2).lo,(a1221.select 4).lo,(a1221.select 3).hi,(a1221.select 7).hi,(a1221.select 6).hi] :=
  tree0072x0.sound (by decide +kernel)
public theorem piece0072 : Closed 7 ⟨-90112,90112⟩ [(a1218.select 7).lo,(a1218.select 5).hi,(a1218.select 2).hi,(a1218.select 6).hi,(a1029.select 4).lo,(a966.select 3).lo,(a1130.select 3).lo,(a833.select 3).lo,(a583.select 2).lo,(a1221.select 4).lo,(a1221.select 3).hi,(a1221.select 7).hi,(a1221.select 6).hi] :=
  goal0072x0

end Hepta.Offset.Dual.S7
