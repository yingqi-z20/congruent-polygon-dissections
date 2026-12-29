module
public import Hepta.Catalog42

/-! Every case is reduced by the kernel, including witness verification. -/

@[expose] public section
namespace Hepta.Q42

set_option maxHeartbeats 50000000
set_option maxRecDepth 4096

private theorem row0 : each42 (batch 0) = true := by decide +kernel
private theorem row1 : each42 (batch 1) = true := by decide +kernel
private theorem row2 : each42 (batch 2) = true := by decide +kernel
private theorem row3 : each42 (batch 3) = true := by decide +kernel
private theorem row4 : each42 (batch 4) = true := by decide +kernel
private theorem row5 : each42 (batch 5) = true := by decide +kernel
private theorem row6 : each42 (batch 6) = true := by decide +kernel
private theorem row7 : each42 (batch 7) = true := by decide +kernel
private theorem row8 : each42 (batch 8) = true := by decide +kernel
private theorem row9 : each42 (batch 9) = true := by decide +kernel
private theorem row10 : each42 (batch 10) = true := by decide +kernel
private theorem row11 : each42 (batch 11) = true := by decide +kernel
private theorem row12 : each42 (batch 12) = true := by decide +kernel
private theorem row13 : each42 (batch 13) = true := by decide +kernel
private theorem row14 : each42 (batch 14) = true := by decide +kernel
private theorem row15 : each42 (batch 15) = true := by decide +kernel
private theorem row16 : each42 (batch 16) = true := by decide +kernel
private theorem row17 : each42 (batch 17) = true := by decide +kernel
private theorem row18 : each42 (batch 18) = true := by decide +kernel
private theorem row19 : each42 (batch 19) = true := by decide +kernel
private theorem row20 : each42 (batch 20) = true := by decide +kernel
private theorem row21 : each42 (batch 21) = true := by decide +kernel
private theorem row22 : each42 (batch 22) = true := by decide +kernel
private theorem row23 : each42 (batch 23) = true := by decide +kernel
private theorem row24 : each42 (batch 24) = true := by decide +kernel
private theorem row25 : each42 (batch 25) = true := by decide +kernel
private theorem row26 : each42 (batch 26) = true := by decide +kernel
private theorem row27 : each42 (batch 27) = true := by decide +kernel
private theorem row28 : each42 (batch 28) = true := by decide +kernel
private theorem row29 : each42 (batch 29) = true := by decide +kernel
private theorem row30 : each42 (batch 30) = true := by decide +kernel
private theorem row31 : each42 (batch 31) = true := by decide +kernel
private theorem row32 : each42 (batch 32) = true := by decide +kernel
private theorem row33 : each42 (batch 33) = true := by decide +kernel
private theorem row34 : each42 (batch 34) = true := by decide +kernel
private theorem row35 : each42 (batch 35) = true := by decide +kernel
private theorem row36 : each42 (batch 36) = true := by decide +kernel
private theorem row37 : each42 (batch 37) = true := by decide +kernel
private theorem row38 : each42 (batch 38) = true := by decide +kernel
private theorem row39 : each42 (batch 39) = true := by decide +kernel
private theorem row40 : each42 (batch 40) = true := by decide +kernel
private theorem row41 : each42 (batch 41) = true := by decide +kernel

theorem checked : each42 (fun a => each42 (batch a)) = true := by
  have h (p : ℕ → Bool) : each42 p = (p 0 && p 1 && p 2 && p 3 && p 4 && p 5 && p 6 && p 7 && p 8 && p 9 && p 10 && p 11 && p 12 && p 13 && p 14 && p 15 && p 16 && p 17 && p 18 && p 19 && p 20 && p 21 && p 22 && p 23 && p 24 && p 25 && p 26 && p 27 && p 28 && p 29 && p 30 && p 31 && p 32 && p 33 && p 34 && p 35 && p 36 && p 37 && p 38 && p 39 && p 40 && p 41) := by
    simp [each42,show List.range 42 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41] by decide,Bool.and_assoc]
  rw [h]
  simp only [row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14,row15,row16,row17,row18,row19,row20,row21,row22,row23,row24,row25,row26,row27,row28,row29,row30,row31,row32,row33,row34,row35,row36,row37,row38,row39,row40,row41]
  rfl

end Hepta.Q42
