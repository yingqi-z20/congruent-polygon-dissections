module
public import Hepta.CheckTwin

@[expose] public section
namespace Hepta.RotBound

set_option maxRecDepth 4096
set_option maxHeartbeats 100000000
theorem test1 : batch 1 = true := by decide +kernel
theorem test3 : batch 3 = true := by decide +kernel
theorem test5 : batch 5 = true := by decide +kernel

end Hepta.RotBound
