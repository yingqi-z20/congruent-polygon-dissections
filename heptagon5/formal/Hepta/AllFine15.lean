module
public import Hepta.FineBase
public import Hepta.SectorAP15_1_00
public import Hepta.SectorAP15_1_01
public import Hepta.SectorAP15_1_02
public import Hepta.SectorAP15_1_03
public import Hepta.SectorAP15_1_04
public import Hepta.SectorAP15_1_05
public import Hepta.SectorAP15_1_06
public import Hepta.SectorAP15_1_07
public import Hepta.SectorAP15_1_08
public import Hepta.SectorAP15_1_09
public import Hepta.SectorAP15_1_10
public import Hepta.SectorAP15_1_11
public import Hepta.SectorAP15_1_12
public import Hepta.SectorAP15_1_13
public import Hepta.SectorAP15_1_14
public import Hepta.SectorAP15_1_15
public import Hepta.SectorAP15_1_16
public import Hepta.SectorAP15_1_17
public import Hepta.SectorAP15_1_18
public import Hepta.SectorAP15_1_19
public import Hepta.SectorAP15_1_20
public import Hepta.SectorAP15_1_21
public import Hepta.SectorAP15_2_00
public import Hepta.SectorAP15_2_01
public import Hepta.SectorAP15_2_02
public import Hepta.SectorAP15_2_03
public import Hepta.SectorAP15_2_04
public import Hepta.SectorAP15_2_05
public import Hepta.SectorAP15_2_06
public import Hepta.SectorAP15_2_07
public import Hepta.SectorAP15_2_08
public import Hepta.SectorAP15_2_09
public import Hepta.SectorAP15_2_10
public import Hepta.SectorAP15_2_11
public import Hepta.SectorAP15_2_12
public import Hepta.SectorAP15_2_13
public import Hepta.SectorAP15_2_14
public import Hepta.SectorAP15_2_15
public import Hepta.SectorAP15_2_16
public import Hepta.SectorAP15_2_17
public import Hepta.SectorAP15_2_18
public import Hepta.SectorAP15_2_19
public import Hepta.SectorAP15_2_20
public import Hepta.SectorAP15_2_21
public import Hepta.SectorAP15_4_00
public import Hepta.SectorAP15_4_01
public import Hepta.SectorAP15_4_02
public import Hepta.SectorAP15_4_03
public import Hepta.SectorAP15_4_04
public import Hepta.SectorAP15_4_05
public import Hepta.SectorAP15_4_06
public import Hepta.SectorAP15_4_07
public import Hepta.SectorAP15_4_08
public import Hepta.SectorAP15_4_09
public import Hepta.SectorAP15_4_10
public import Hepta.SectorAP15_4_11
public import Hepta.SectorAP15_4_12
public import Hepta.SectorAP15_4_13
public import Hepta.SectorAP15_4_14
public import Hepta.SectorAP15_4_15
public import Hepta.SectorAP15_4_16
public import Hepta.SectorAP15_4_17
public import Hepta.SectorAP15_4_18
public import Hepta.SectorAP15_4_19
public import Hepta.SectorAP15_4_20
public import Hepta.SectorAP15_4_21
public import Hepta.SectorAP15_7_00
public import Hepta.SectorAP15_7_01
public import Hepta.SectorAP15_7_02
public import Hepta.SectorAP15_7_03
public import Hepta.SectorAP15_7_04
public import Hepta.SectorAP15_7_05
public import Hepta.SectorAP15_7_06
public import Hepta.SectorAP15_7_07
public import Hepta.SectorAP15_7_08
public import Hepta.SectorAP15_7_09
public import Hepta.SectorAP15_7_10
public import Hepta.SectorAP15_7_11
public import Hepta.SectorAP15_7_12
public import Hepta.SectorAP15_7_13
public import Hepta.SectorAP15_7_14
public import Hepta.SectorAP15_7_15
public import Hepta.SectorAP15_7_16
public import Hepta.SectorAP15_7_17
public import Hepta.SectorAP15_7_18
public import Hepta.SectorAP15_7_19
public import Hepta.SectorAP15_7_20
public import Hepta.SectorAP15_7_21

@[expose] public section
namespace Hepta.Fine

theorem proof15_1 : Covered 15 84 := by
  intro i hi
  interval_cases i
  · exact full15_1_00
  · exact full15_1_01
  · exact full15_1_02
  · exact full15_1_03
  · exact full15_1_04
  · exact full15_1_05
  · exact full15_1_06
  · exact full15_1_07
  · exact full15_1_08
  · exact full15_1_09
  · exact full15_1_10
  · exact full15_1_11
  · exact full15_1_12
  · exact full15_1_13
  · exact full15_1_14
  · exact full15_1_15
  · exact full15_1_16
  · exact full15_1_17
  · exact full15_1_18
  · exact full15_1_19
  · exact full15_1_20
  · exact full15_1_21

theorem proof15_2 : Covered 15 168 := by
  intro i hi
  interval_cases i
  · exact full15_2_00
  · exact full15_2_01
  · exact full15_2_02
  · exact full15_2_03
  · exact full15_2_04
  · exact full15_2_05
  · exact full15_2_06
  · exact full15_2_07
  · exact full15_2_08
  · exact full15_2_09
  · exact full15_2_10
  · exact full15_2_11
  · exact full15_2_12
  · exact full15_2_13
  · exact full15_2_14
  · exact full15_2_15
  · exact full15_2_16
  · exact full15_2_17
  · exact full15_2_18
  · exact full15_2_19
  · exact full15_2_20
  · exact full15_2_21

theorem proof15_4 : Covered 15 336 := by
  intro i hi
  interval_cases i
  · exact full15_4_00
  · exact full15_4_01
  · exact full15_4_02
  · exact full15_4_03
  · exact full15_4_04
  · exact full15_4_05
  · exact full15_4_06
  · exact full15_4_07
  · exact full15_4_08
  · exact full15_4_09
  · exact full15_4_10
  · exact full15_4_11
  · exact full15_4_12
  · exact full15_4_13
  · exact full15_4_14
  · exact full15_4_15
  · exact full15_4_16
  · exact full15_4_17
  · exact full15_4_18
  · exact full15_4_19
  · exact full15_4_20
  · exact full15_4_21

theorem proof15_7 : Covered 15 588 := by
  intro i hi
  interval_cases i
  · exact full15_7_00
  · exact full15_7_01
  · exact full15_7_02
  · exact full15_7_03
  · exact full15_7_04
  · exact full15_7_05
  · exact full15_7_06
  · exact full15_7_07
  · exact full15_7_08
  · exact full15_7_09
  · exact full15_7_10
  · exact full15_7_11
  · exact full15_7_12
  · exact full15_7_13
  · exact full15_7_14
  · exact full15_7_15
  · exact full15_7_16
  · exact full15_7_17
  · exact full15_7_18
  · exact full15_7_19
  · exact full15_7_20
  · exact full15_7_21

theorem all15 : Checked 15 := by
  intro k hk hc
  have hl : k ≤ 7 := by omega
  interval_cases k
  · exact ((by decide : ¬ Nat.Coprime 0 15) hc).elim
  · exact proof15_1
  · exact proof15_2
  · exact ((by decide : ¬ Nat.Coprime 3 15) hc).elim
  · exact proof15_4
  · exact ((by decide : ¬ Nat.Coprime 5 15) hc).elim
  · exact ((by decide : ¬ Nat.Coprime 6 15) hc).elim
  · exact proof15_7

end Hepta.Fine
