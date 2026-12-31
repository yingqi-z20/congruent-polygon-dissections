module

public import Poly.DirectSixCertData

@[expose] public section

/-! Kernel reduction for the complete list of allowed masks. -/
namespace Poly.DirectSix.Series.Certificate

private theorem w00 : Good 0 W00 := by decide +kernel
private theorem w01 : Good 1 W01 := by decide +kernel
private theorem w02 : Good 2 W02 := by decide +kernel
private theorem w03 : Good 3 W03 := by decide +kernel
private theorem w04 : Good 4 W04 := by decide +kernel
private theorem w05 : Good 5 W05 := by decide +kernel
private theorem w06 : Good 6 W06 := by decide +kernel
private theorem w07 : Good 7 W07 := by decide +kernel
private theorem w08 : Good 8 W08 := by decide +kernel
private theorem w09 : Good 9 W09 := by decide +kernel
private theorem w10 : Good 10 W10 := by decide +kernel
private theorem w11 : Good 11 W11 := by decide +kernel
private theorem w12 : Good 12 W12 := by decide +kernel
private theorem w13 : Good 13 W13 := by decide +kernel
private theorem w14 : Good 14 W14 := by decide +kernel
private theorem w15 : Good 15 W15 := by decide +kernel
private theorem w17 : Good 17 W17 := by decide +kernel
private theorem w18 : Good 18 W18 := by decide +kernel
private theorem w20 : Good 20 W20 := by decide +kernel
private theorem w21 : Good 21 W21 := by decide +kernel
private theorem w23 : Good 23 W23 := by decide +kernel
private theorem w24 : Good 24 W24 := by decide +kernel
private theorem w26 : Good 26 W26 := by decide +kernel
private theorem w27 : Good 27 W27 := by decide +kernel
private theorem w29 : Good 29 W29 := by decide +kernel
private theorem w30 : Good 30 W30 := by decide +kernel

theorem all_good (a : Mask) (ha : allowed a) : ∃ W, Good a W := by
  fin_cases a
  · exact ⟨_,w00⟩
  · exact ⟨_,w01⟩
  · exact ⟨_,w02⟩
  · exact ⟨_,w03⟩
  · exact ⟨_,w04⟩
  · exact ⟨_,w05⟩
  · exact ⟨_,w06⟩
  · exact ⟨_,w07⟩
  · exact ⟨_,w08⟩
  · exact ⟨_,w09⟩
  · exact ⟨_,w10⟩
  · exact ⟨_,w11⟩
  · exact ⟨_,w12⟩
  · exact ⟨_,w13⟩
  · exact ⟨_,w14⟩
  · exact ⟨_,w15⟩
  · exact False.elim ((by decide : ¬ allowed 16) ha)
  · exact ⟨_,w17⟩
  · exact ⟨_,w18⟩
  · exact False.elim ((by decide : ¬ allowed 19) ha)
  · exact ⟨_,w20⟩
  · exact ⟨_,w21⟩
  · exact False.elim ((by decide : ¬ allowed 22) ha)
  · exact ⟨_,w23⟩
  · exact ⟨_,w24⟩
  · exact False.elim ((by decide : ¬ allowed 25) ha)
  · exact ⟨_,w26⟩
  · exact ⟨_,w27⟩
  · exact False.elim ((by decide : ¬ allowed 28) ha)
  · exact ⟨_,w29⟩
  · exact ⟨_,w30⟩
  · exact False.elim ((by decide : ¬ allowed 31) ha)

end Poly.DirectSix.Series.Certificate
