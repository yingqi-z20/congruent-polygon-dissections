module
public import Hepta.BasisX42

/-! Seven-by-seven batches. Every input is checked by kernel reduction. -/
@[expose] public section
namespace Hepta.X42
set_option maxHeartbeats 100000000
set_option maxRecDepth 4096

private theorem t00 : batch 1 0 0 0 = true := by decide +kernel
private theorem t01 : batch 1 0 0 1 = true := by decide +kernel
private theorem t02 : batch 1 0 0 2 = true := by decide +kernel
private theorem t03 : batch 1 0 0 3 = true := by decide +kernel
private theorem t04 : batch 1 0 0 4 = true := by decide +kernel
private theorem t05 : batch 1 0 0 5 = true := by decide +kernel
private theorem t06 : batch 1 0 0 6 = true := by decide +kernel
private theorem row0 : all (batch 1 0 0) = true := by
  apply combine
  · exact t00
  · exact t01
  · exact t02
  · exact t03
  · exact t04
  · exact t05
  · exact t06

private theorem t10 : batch 1 0 1 0 = true := by decide +kernel
private theorem t11 : batch 1 0 1 1 = true := by decide +kernel
private theorem t12 : batch 1 0 1 2 = true := by decide +kernel
private theorem t13 : batch 1 0 1 3 = true := by decide +kernel
private theorem t14 : batch 1 0 1 4 = true := by decide +kernel
private theorem t15 : batch 1 0 1 5 = true := by decide +kernel
private theorem t16 : batch 1 0 1 6 = true := by decide +kernel
private theorem row1 : all (batch 1 0 1) = true := by
  apply combine
  · exact t10
  · exact t11
  · exact t12
  · exact t13
  · exact t14
  · exact t15
  · exact t16

private theorem t20 : batch 1 0 2 0 = true := by decide +kernel
private theorem t21 : batch 1 0 2 1 = true := by decide +kernel
private theorem t22 : batch 1 0 2 2 = true := by decide +kernel
private theorem t23 : batch 1 0 2 3 = true := by decide +kernel
private theorem t24 : batch 1 0 2 4 = true := by decide +kernel
private theorem t25 : batch 1 0 2 5 = true := by decide +kernel
private theorem t26 : batch 1 0 2 6 = true := by decide +kernel
private theorem row2 : all (batch 1 0 2) = true := by
  apply combine
  · exact t20
  · exact t21
  · exact t22
  · exact t23
  · exact t24
  · exact t25
  · exact t26

private theorem t30 : batch 1 0 3 0 = true := by decide +kernel
private theorem t31 : batch 1 0 3 1 = true := by decide +kernel
private theorem t32 : batch 1 0 3 2 = true := by decide +kernel
private theorem t33 : batch 1 0 3 3 = true := by decide +kernel
private theorem t34 : batch 1 0 3 4 = true := by decide +kernel
private theorem t35 : batch 1 0 3 5 = true := by decide +kernel
private theorem t36 : batch 1 0 3 6 = true := by decide +kernel
private theorem row3 : all (batch 1 0 3) = true := by
  apply combine
  · exact t30
  · exact t31
  · exact t32
  · exact t33
  · exact t34
  · exact t35
  · exact t36

private theorem t40 : batch 1 0 4 0 = true := by decide +kernel
private theorem t41 : batch 1 0 4 1 = true := by decide +kernel
private theorem t42 : batch 1 0 4 2 = true := by decide +kernel
private theorem t43 : batch 1 0 4 3 = true := by decide +kernel
private theorem t44 : batch 1 0 4 4 = true := by decide +kernel
private theorem t45 : batch 1 0 4 5 = true := by decide +kernel
private theorem t46 : batch 1 0 4 6 = true := by decide +kernel
private theorem row4 : all (batch 1 0 4) = true := by
  apply combine
  · exact t40
  · exact t41
  · exact t42
  · exact t43
  · exact t44
  · exact t45
  · exact t46

private theorem t50 : batch 1 0 5 0 = true := by decide +kernel
private theorem t51 : batch 1 0 5 1 = true := by decide +kernel
private theorem t52 : batch 1 0 5 2 = true := by decide +kernel
private theorem t53 : batch 1 0 5 3 = true := by decide +kernel
private theorem t54 : batch 1 0 5 4 = true := by decide +kernel
private theorem t55 : batch 1 0 5 5 = true := by decide +kernel
private theorem t56 : batch 1 0 5 6 = true := by decide +kernel
private theorem row5 : all (batch 1 0 5) = true := by
  apply combine
  · exact t50
  · exact t51
  · exact t52
  · exact t53
  · exact t54
  · exact t55
  · exact t56

private theorem t60 : batch 1 0 6 0 = true := by decide +kernel
private theorem t61 : batch 1 0 6 1 = true := by decide +kernel
private theorem t62 : batch 1 0 6 2 = true := by decide +kernel
private theorem t63 : batch 1 0 6 3 = true := by decide +kernel
private theorem t64 : batch 1 0 6 4 = true := by decide +kernel
private theorem t65 : batch 1 0 6 5 = true := by decide +kernel
private theorem t66 : batch 1 0 6 6 = true := by decide +kernel
private theorem row6 : all (batch 1 0 6) = true := by
  apply combine
  · exact t60
  · exact t61
  · exact t62
  · exact t63
  · exact t64
  · exact t65
  · exact t66

theorem segment10 : block 1 0 = true := by
  apply combine
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6

end Hepta.X42
