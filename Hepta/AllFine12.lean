module
public import Hepta.FineBase
public import Hepta.SectorAP12_1_00
public import Hepta.SectorAP12_1_01
public import Hepta.SectorAP12_1_02
public import Hepta.SectorAP12_1_03
public import Hepta.SectorAP12_1_04
public import Hepta.SectorAP12_1_05
public import Hepta.SectorAP12_1_06
public import Hepta.SectorAP12_1_07
public import Hepta.SectorAP12_1_08
public import Hepta.SectorAP12_1_09
public import Hepta.SectorAP12_1_10
public import Hepta.SectorAP12_1_11
public import Hepta.SectorAP12_1_12
public import Hepta.SectorAP12_1_13
public import Hepta.SectorAP12_1_14
public import Hepta.SectorAP12_1_15
public import Hepta.SectorAP12_1_16
public import Hepta.SectorAP12_1_17
public import Hepta.SectorAP12_1_18
public import Hepta.SectorAP12_1_19
public import Hepta.SectorAP12_1_20
public import Hepta.SectorAP12_1_21
public import Hepta.SectorAP12_5_00
public import Hepta.SectorAP12_5_01
public import Hepta.SectorAP12_5_02
public import Hepta.SectorAP12_5_03
public import Hepta.SectorAP12_5_04
public import Hepta.SectorAP12_5_05
public import Hepta.SectorAP12_5_06
public import Hepta.SectorAP12_5_07
public import Hepta.SectorAP12_5_08
public import Hepta.SectorAP12_5_09
public import Hepta.SectorAP12_5_10
public import Hepta.SectorAP12_5_11
public import Hepta.SectorAP12_5_12
public import Hepta.SectorAP12_5_13
public import Hepta.SectorAP12_5_14
public import Hepta.SectorAP12_5_15
public import Hepta.SectorAP12_5_16
public import Hepta.SectorAP12_5_17
public import Hepta.SectorAP12_5_18
public import Hepta.SectorAP12_5_19
public import Hepta.SectorAP12_5_20
public import Hepta.SectorAP12_5_21

@[expose] public section
namespace Hepta.Fine

theorem proof12_1 : Covered 12 105 := by
  intro i hi
  interval_cases i
  · exact full12_1_00
  · exact full12_1_01
  · exact full12_1_02
  · exact full12_1_03
  · exact full12_1_04
  · exact full12_1_05
  · exact full12_1_06
  · exact full12_1_07
  · exact full12_1_08
  · exact full12_1_09
  · exact full12_1_10
  · exact full12_1_11
  · exact full12_1_12
  · exact full12_1_13
  · exact full12_1_14
  · exact full12_1_15
  · exact full12_1_16
  · exact full12_1_17
  · exact full12_1_18
  · exact full12_1_19
  · exact full12_1_20
  · exact full12_1_21

theorem proof12_5 : Covered 12 525 := by
  intro i hi
  interval_cases i
  · exact full12_5_00
  · exact full12_5_01
  · exact full12_5_02
  · exact full12_5_03
  · exact full12_5_04
  · exact full12_5_05
  · exact full12_5_06
  · exact full12_5_07
  · exact full12_5_08
  · exact full12_5_09
  · exact full12_5_10
  · exact full12_5_11
  · exact full12_5_12
  · exact full12_5_13
  · exact full12_5_14
  · exact full12_5_15
  · exact full12_5_16
  · exact full12_5_17
  · exact full12_5_18
  · exact full12_5_19
  · exact full12_5_20
  · exact full12_5_21

theorem all12 : Checked 12 := by
  intro k hk hc
  have hl : k ≤ 6 := by omega
  interval_cases k
  · exact ((by decide : ¬ Nat.Coprime 0 12) hc).elim
  · exact proof12_1
  · exact ((by decide : ¬ Nat.Coprime 2 12) hc).elim
  · exact ((by decide : ¬ Nat.Coprime 3 12) hc).elim
  · exact ((by decide : ¬ Nat.Coprime 4 12) hc).elim
  · exact proof12_5
  · exact ((by decide : ¬ Nat.Coprime 6 12) hc).elim

end Hepta.Fine
