module
public import Hepta.FineBase
public import Hepta.SectorAP9_1_00
public import Hepta.SectorAP9_1_01
public import Hepta.SectorAP9_1_02
public import Hepta.SectorAP9_1_03
public import Hepta.SectorAP9_1_04
public import Hepta.SectorAP9_1_05
public import Hepta.SectorAP9_1_06
public import Hepta.SectorAP9_1_07
public import Hepta.SectorAP9_1_08
public import Hepta.SectorAP9_1_09
public import Hepta.SectorAP9_1_10
public import Hepta.SectorAP9_1_11
public import Hepta.SectorAP9_1_12
public import Hepta.SectorAP9_1_13
public import Hepta.SectorAP9_1_14
public import Hepta.SectorAP9_1_15
public import Hepta.SectorAP9_1_16
public import Hepta.SectorAP9_1_17
public import Hepta.SectorAP9_1_18
public import Hepta.SectorAP9_1_19
public import Hepta.SectorAP9_1_20
public import Hepta.SectorAP9_1_21
public import Hepta.SectorAP9_2_00
public import Hepta.SectorAP9_2_01
public import Hepta.SectorAP9_2_02
public import Hepta.SectorAP9_2_03
public import Hepta.SectorAP9_2_04
public import Hepta.SectorAP9_2_05
public import Hepta.SectorAP9_2_06
public import Hepta.SectorAP9_2_07
public import Hepta.SectorAP9_2_08
public import Hepta.SectorAP9_2_09
public import Hepta.SectorAP9_2_10
public import Hepta.SectorAP9_2_11
public import Hepta.SectorAP9_2_12
public import Hepta.SectorAP9_2_13
public import Hepta.SectorAP9_2_14
public import Hepta.SectorAP9_2_15
public import Hepta.SectorAP9_2_16
public import Hepta.SectorAP9_2_17
public import Hepta.SectorAP9_2_18
public import Hepta.SectorAP9_2_19
public import Hepta.SectorAP9_2_20
public import Hepta.SectorAP9_2_21
public import Hepta.SectorAP9_4_00
public import Hepta.SectorAP9_4_01
public import Hepta.SectorAP9_4_02
public import Hepta.SectorAP9_4_03
public import Hepta.SectorAP9_4_04
public import Hepta.SectorAP9_4_05
public import Hepta.SectorAP9_4_06
public import Hepta.SectorAP9_4_07
public import Hepta.SectorAP9_4_08
public import Hepta.SectorAP9_4_09
public import Hepta.SectorAP9_4_10
public import Hepta.SectorAP9_4_11
public import Hepta.SectorAP9_4_12
public import Hepta.SectorAP9_4_13
public import Hepta.SectorAP9_4_14
public import Hepta.SectorAP9_4_15
public import Hepta.SectorAP9_4_16
public import Hepta.SectorAP9_4_17
public import Hepta.SectorAP9_4_18
public import Hepta.SectorAP9_4_19
public import Hepta.SectorAP9_4_20
public import Hepta.SectorAP9_4_21

@[expose] public section
namespace Hepta.Fine

theorem proof9_1 : Covered 9 140 := by
  intro i hi
  interval_cases i
  · exact full9_1_00
  · exact full9_1_01
  · exact full9_1_02
  · exact full9_1_03
  · exact full9_1_04
  · exact full9_1_05
  · exact full9_1_06
  · exact full9_1_07
  · exact full9_1_08
  · exact full9_1_09
  · exact full9_1_10
  · exact full9_1_11
  · exact full9_1_12
  · exact full9_1_13
  · exact full9_1_14
  · exact full9_1_15
  · exact full9_1_16
  · exact full9_1_17
  · exact full9_1_18
  · exact full9_1_19
  · exact full9_1_20
  · exact full9_1_21

theorem proof9_2 : Covered 9 280 := by
  intro i hi
  interval_cases i
  · exact full9_2_00
  · exact full9_2_01
  · exact full9_2_02
  · exact full9_2_03
  · exact full9_2_04
  · exact full9_2_05
  · exact full9_2_06
  · exact full9_2_07
  · exact full9_2_08
  · exact full9_2_09
  · exact full9_2_10
  · exact full9_2_11
  · exact full9_2_12
  · exact full9_2_13
  · exact full9_2_14
  · exact full9_2_15
  · exact full9_2_16
  · exact full9_2_17
  · exact full9_2_18
  · exact full9_2_19
  · exact full9_2_20
  · exact full9_2_21

theorem proof9_4 : Covered 9 560 := by
  intro i hi
  interval_cases i
  · exact full9_4_00
  · exact full9_4_01
  · exact full9_4_02
  · exact full9_4_03
  · exact full9_4_04
  · exact full9_4_05
  · exact full9_4_06
  · exact full9_4_07
  · exact full9_4_08
  · exact full9_4_09
  · exact full9_4_10
  · exact full9_4_11
  · exact full9_4_12
  · exact full9_4_13
  · exact full9_4_14
  · exact full9_4_15
  · exact full9_4_16
  · exact full9_4_17
  · exact full9_4_18
  · exact full9_4_19
  · exact full9_4_20
  · exact full9_4_21

theorem all9 : Checked 9 := by
  intro k hk hc
  have hl : k ≤ 4 := by omega
  interval_cases k
  · exact ((by decide : ¬ Nat.Coprime 0 9) hc).elim
  · exact proof9_1
  · exact proof9_2
  · exact ((by decide : ¬ Nat.Coprime 3 9) hc).elim
  · exact proof9_4

end Hepta.Fine
