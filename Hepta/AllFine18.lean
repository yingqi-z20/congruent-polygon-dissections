module
public import Hepta.FineBase
public import Hepta.SectorAP18_1_00
public import Hepta.SectorAP18_1_01
public import Hepta.SectorAP18_1_02
public import Hepta.SectorAP18_1_03
public import Hepta.SectorAP18_1_04
public import Hepta.SectorAP18_1_05
public import Hepta.SectorAP18_1_06
public import Hepta.SectorAP18_1_07
public import Hepta.SectorAP18_1_08
public import Hepta.SectorAP18_1_09
public import Hepta.SectorAP18_1_10
public import Hepta.SectorAP18_1_11
public import Hepta.SectorAP18_1_12
public import Hepta.SectorAP18_1_13
public import Hepta.SectorAP18_1_14
public import Hepta.SectorAP18_1_15
public import Hepta.SectorAP18_1_16
public import Hepta.SectorAP18_1_17
public import Hepta.SectorAP18_1_18
public import Hepta.SectorAP18_1_19
public import Hepta.SectorAP18_1_20
public import Hepta.SectorAP18_1_21
public import Hepta.SectorAP18_5_00
public import Hepta.SectorAP18_5_01
public import Hepta.SectorAP18_5_02
public import Hepta.SectorAP18_5_03
public import Hepta.SectorAP18_5_04
public import Hepta.SectorAP18_5_05
public import Hepta.SectorAP18_5_06
public import Hepta.SectorAP18_5_07
public import Hepta.SectorAP18_5_08
public import Hepta.SectorAP18_5_09
public import Hepta.SectorAP18_5_10
public import Hepta.SectorAP18_5_11
public import Hepta.SectorAP18_5_12
public import Hepta.SectorAP18_5_13
public import Hepta.SectorAP18_5_14
public import Hepta.SectorAP18_5_15
public import Hepta.SectorAP18_5_16
public import Hepta.SectorAP18_5_17
public import Hepta.SectorAP18_5_18
public import Hepta.SectorAP18_5_19
public import Hepta.SectorAP18_5_20
public import Hepta.SectorAP18_5_21
public import Hepta.SectorAP18_7_00
public import Hepta.SectorAP18_7_01
public import Hepta.SectorAP18_7_02
public import Hepta.SectorAP18_7_03
public import Hepta.SectorAP18_7_04
public import Hepta.SectorAP18_7_05
public import Hepta.SectorAP18_7_06
public import Hepta.SectorAP18_7_07
public import Hepta.SectorAP18_7_08
public import Hepta.SectorAP18_7_09
public import Hepta.SectorAP18_7_10
public import Hepta.SectorAP18_7_11
public import Hepta.SectorAP18_7_12
public import Hepta.SectorAP18_7_13
public import Hepta.SectorAP18_7_14
public import Hepta.SectorAP18_7_15
public import Hepta.SectorAP18_7_16
public import Hepta.SectorAP18_7_17
public import Hepta.SectorAP18_7_18
public import Hepta.SectorAP18_7_19
public import Hepta.SectorAP18_7_20
public import Hepta.SectorAP18_7_21

@[expose] public section
namespace Hepta.Fine

theorem proof18_1 : Covered 18 70 := by
  intro i hi
  interval_cases i
  · exact full18_1_00
  · exact full18_1_01
  · exact full18_1_02
  · exact full18_1_03
  · exact full18_1_04
  · exact full18_1_05
  · exact full18_1_06
  · exact full18_1_07
  · exact full18_1_08
  · exact full18_1_09
  · exact full18_1_10
  · exact full18_1_11
  · exact full18_1_12
  · exact full18_1_13
  · exact full18_1_14
  · exact full18_1_15
  · exact full18_1_16
  · exact full18_1_17
  · exact full18_1_18
  · exact full18_1_19
  · exact full18_1_20
  · exact full18_1_21

theorem proof18_5 : Covered 18 350 := by
  intro i hi
  interval_cases i
  · exact full18_5_00
  · exact full18_5_01
  · exact full18_5_02
  · exact full18_5_03
  · exact full18_5_04
  · exact full18_5_05
  · exact full18_5_06
  · exact full18_5_07
  · exact full18_5_08
  · exact full18_5_09
  · exact full18_5_10
  · exact full18_5_11
  · exact full18_5_12
  · exact full18_5_13
  · exact full18_5_14
  · exact full18_5_15
  · exact full18_5_16
  · exact full18_5_17
  · exact full18_5_18
  · exact full18_5_19
  · exact full18_5_20
  · exact full18_5_21

theorem proof18_7 : Covered 18 490 := by
  intro i hi
  interval_cases i
  · exact full18_7_00
  · exact full18_7_01
  · exact full18_7_02
  · exact full18_7_03
  · exact full18_7_04
  · exact full18_7_05
  · exact full18_7_06
  · exact full18_7_07
  · exact full18_7_08
  · exact full18_7_09
  · exact full18_7_10
  · exact full18_7_11
  · exact full18_7_12
  · exact full18_7_13
  · exact full18_7_14
  · exact full18_7_15
  · exact full18_7_16
  · exact full18_7_17
  · exact full18_7_18
  · exact full18_7_19
  · exact full18_7_20
  · exact full18_7_21

theorem all18 : Checked 18 := by
  intro k hk hc
  have hl : k ≤ 9 := by omega
  interval_cases k
  · exact ((by decide : ¬ Nat.Coprime 0 18) hc).elim
  · exact proof18_1
  · exact ((by decide : ¬ Nat.Coprime 2 18) hc).elim
  · exact ((by decide : ¬ Nat.Coprime 3 18) hc).elim
  · exact ((by decide : ¬ Nat.Coprime 4 18) hc).elim
  · exact proof18_5
  · exact ((by decide : ¬ Nat.Coprime 6 18) hc).elim
  · exact proof18_7
  · exact ((by decide : ¬ Nat.Coprime 8 18) hc).elim
  · exact ((by decide : ¬ Nat.Coprime 9 18) hc).elim

end Hepta.Fine
