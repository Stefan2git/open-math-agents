import Seven257StopQuad
/-! Adaptive certificate for the residual with 17 included and 19 absent. -/
namespace Seed257Only17
open CapacityStopQuad (possible cut)
open CapacityFrontier (S)
def s24 : S := (524222,[17,13183,40063,131071,262111,499711],83)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h24 : ¬possible s24 := by
  apply cut 13 0x3ca4e9a79cc328200e8a4f9c3e20028a310e88c80 _ [] (by decide +kernel)
  simp

end Seed257Only17
