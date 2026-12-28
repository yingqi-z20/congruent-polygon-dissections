module
public import Hepta.ArcAll
public import Hepta.Interval3_00
public import Hepta.Interval3_01
public import Hepta.Interval3_02
public import Hepta.Interval3_03
public import Hepta.Interval3_04
public import Hepta.Interval3_05
public import Hepta.Interval3_06
public import Hepta.Interval3_07

@[expose] public section
noncomputable section
namespace Hepta.Arc
open Complex
open scoped ComplexConjugate

open Q42 Petal
variable {ρ : ℂ}

theorem proved3 : Proof3 := by
  intro i hi
  interval_cases i
  · exact full3_00
  · exact full3_01
  · exact full3_02
  · exact full3_03
  · exact full3_04
  · exact full3_05
  · exact full3_06
  · exact full3_07

end Hepta.Arc

