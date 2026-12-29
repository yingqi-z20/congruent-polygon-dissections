module
public import Hepta.CheckTwin

@[expose] public section
namespace Hepta.RotBound

set_option maxRecDepth 4096
set_option maxHeartbeats 100000000
theorem test0 : batch 0 = true := by decide +kernel
theorem test2 : batch 2 = true := by decide +kernel
theorem test4 : batch 4 = true := by decide +kernel
theorem test6 : batch 6 = true := by decide +kernel

end Hepta.RotBound
