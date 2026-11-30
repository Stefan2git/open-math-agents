import Seven257StopQuad
/-! Adaptive certificate for the residual with 17 included and 19 absent. -/
namespace Seed257Only17
open CapacityStopQuad (possible cut)
open CapacityFrontier (S)
def s23 : S := (524222,[17,61,13183,40063,131071,262111],70)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h23 : ¬possible s23 := by
  apply cut 12 0x2a0cce3290e4b8b8a02903a62980a38a0038a213e20b0a280a23080a0 _ [] (by decide +kernel)
  simp

end Seed257Only17
