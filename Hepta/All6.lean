module
public import Hepta.ArcAll
public import Hepta.Interval6_00
public import Hepta.Interval6_01
public import Hepta.Interval6_02
public import Hepta.Interval6_03
public import Hepta.Interval6_04
public import Hepta.Interval6_05
public import Hepta.Interval6_06
public import Hepta.Interval6_07
public import Hepta.Interval6_08
public import Hepta.Interval6_09
public import Hepta.Interval6_10
public import Hepta.Interval6_11
public import Hepta.Interval6_12
public import Hepta.Interval6_13
public import Hepta.Interval6_14
public import Hepta.Interval6_15
public import Hepta.Interval6_16
public import Hepta.Interval6_17
public import Hepta.Interval6_18
public import Hepta.Interval6_19
public import Hepta.Interval6_20
public import Hepta.Interval6_21

@[expose] public section
noncomputable section
namespace Hepta.Arc
open Complex
open scoped ComplexConjugate

open Q42 Petal
variable {ρ : ℂ}

theorem proved6 : Proof6 := by
  intro i hi
  interval_cases i
  · exact full6_00
  · exact full6_01
  · exact full6_02
  · exact full6_03
  · exact full6_04
  · exact full6_05
  · exact full6_06
  · exact full6_07
  · exact full6_08
  · exact full6_09
  · exact full6_10
  · exact full6_11
  · exact full6_12
  · exact full6_13
  · exact full6_14
  · exact full6_15
  · exact full6_16
  · exact full6_17
  · exact full6_18
  · exact full6_19
  · exact full6_20
  · exact full6_21

end Hepta.Arc

