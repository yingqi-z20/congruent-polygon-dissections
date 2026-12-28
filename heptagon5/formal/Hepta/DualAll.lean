module
public import Hepta.OffGoal
public import Hepta.Dual00Join
public import Hepta.Dual01Join
public import Hepta.Dual02Join
public import Hepta.Dual03Join
public import Hepta.Dual04Join
public import Hepta.Dual05Join
public import Hepta.Dual06Join
public import Hepta.Dual07Join
public import Hepta.Dual08Join
public import Hepta.Dual09Join
public import Hepta.Dual10Join
public import Hepta.Dual11Join
public import Hepta.Dual12Join
public import Hepta.Dual13Join
public import Hepta.Dual14Join
public import Hepta.Dual15Join
public import Hepta.Dual16Join
public import Hepta.Dual17Join
public import Hepta.Dual18Join
public import Hepta.Dual19Join
public import Hepta.Dual20Join
public import Hepta.Dual21Join

@[expose] public section

namespace Hepta

/-- The closed starting segment with no extra sign assumptions, for every
sector in the reduction of the relative order six case. -/
theorem Offset.Dual.all_closed : Offset.Dual.All := by
  intro s hs
  interval_cases s
  · exact Offset.Dual.S0.done
  · exact Offset.Dual.S1.done
  · exact Offset.Dual.S2.done
  · exact Offset.Dual.S3.done
  · exact Offset.Dual.S4.done
  · exact Offset.Dual.S5.done
  · exact Offset.Dual.S6.done
  · exact Offset.Dual.S7.done
  · exact Offset.Dual.S8.done
  · exact Offset.Dual.S9.done
  · exact Offset.Dual.S10.done
  · exact Offset.Dual.S11.done
  · exact Offset.Dual.S12.done
  · exact Offset.Dual.S13.done
  · exact Offset.Dual.S14.done
  · exact Offset.Dual.S15.done
  · exact Offset.Dual.S16.done
  · exact Offset.Dual.S17.done
  · exact Offset.Dual.S18.done
  · exact Offset.Dual.S19.done
  · exact Offset.Dual.S20.done
  · exact Offset.Dual.S21.done

/-- The regular heptagon admits no dissection into five congruent finite
polygonal unions. The isometries may reverse orientation. -/
theorem not_five : ¬ Five 7 :=
  not_five_of_dual Offset.Dual.all_closed

end Hepta
