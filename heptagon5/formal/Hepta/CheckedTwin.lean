module
public import Hepta.CheckedTwin0
public import Hepta.CheckedTwin1

@[expose] public section
namespace Hepta.RotBound

theorem checked : batch 0 = true ∧ batch 1 = true ∧ batch 2 = true ∧ batch 3 = true ∧ batch 4 = true ∧ batch 5 = true ∧ batch 6 = true := by
  exact ⟨test0,test1,test2,test3,test4,test5,test6⟩

end Hepta.RotBound
