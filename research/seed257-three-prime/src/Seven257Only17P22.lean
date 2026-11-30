import Seven257StopQuad
/-! Adaptive certificate for the residual with 17 included and 19 absent. -/
namespace Seed257Only17
open CapacityStopQuad (possible cut)
open CapacityFrontier (S)
def s22 : S := (4194272,[17,61,13183,40063,131071,524221,524287],90)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h22 : ¬possible s22 := by
  apply cut 9 0x2e0a76a24e0f3328800a28798a0f2828c0e28800 _ [] (by decide +kernel)
  simp

end Seed257Only17
