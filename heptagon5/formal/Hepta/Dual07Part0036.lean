module
public import Hepta.Dual07Clauses00
public import Hepta.Dual07Clauses01
public import Hepta.Dual07Clauses02
public import Hepta.Dual07Clauses05

namespace Hepta.Offset.Dual.S7
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option linter.style.longLine false
def tree0036x0 : Tree 7 := (close a26 [115475634994632323356336600399110686212579460805545108075664773235,115475634994632323356336600399110686212579460805545108075664773235,25669314167950761410630658255355179289659119044327703611317613192564763498053026778657536967201750113713119237,356811923093413220490227835862137041080078338,16,0])
theorem goal0036x0 : Closed 7 ⟨-90112,90112⟩ [(a26.select 5).hi,(a26.select 4).hi,(a188.select 4).lo,(a1073.select 4).lo,(a140.select 5).lo,(a140.select 4).hi,(a384.select 1).lo,(a469.select 5).lo,(a146.select 3).lo,(a187.select 4).lo,(a461.select 3).lo,(a1221.select 6).lo] :=
  tree0036x0.sound (by decide +kernel)
public theorem piece0036 : Closed 7 ⟨-90112,90112⟩ [(a26.select 5).hi,(a26.select 4).hi,(a188.select 4).lo,(a1073.select 4).lo,(a140.select 5).lo,(a140.select 4).hi,(a384.select 1).lo,(a469.select 5).lo,(a146.select 3).lo,(a187.select 4).lo,(a461.select 3).lo,(a1221.select 6).lo] :=
  goal0036x0

end Hepta.Offset.Dual.S7
