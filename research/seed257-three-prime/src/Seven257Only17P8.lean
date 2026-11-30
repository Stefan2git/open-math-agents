import Seven257StopQuad
/-! Adaptive certificate for the residual with 17 included and 19 absent. -/
namespace Seed257Only17
open CapacityStopQuad (possible cut)
open CapacityFrontier (S)
def s8 : S := (33548288,[127,631,110281,131071,1048573,8123383,33548287],114)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h8 : ¬possible s8 := by
  apply cut 10 0x38a6282a20a0a204f8d38cb3381e84298a607a00 _ [] (by decide +kernel)
  simp

end Seed257Only17
