import Seven257StopQuad
/-! Adaptive certificate for the residual with 17 included and 19 absent. -/
namespace Seed257Only17
open CapacityStopQuad (possible cut)
open CapacityFrontier (S)
def s21 : S := (265472,[17,61,8191,13183,40063,131071],65)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h21 : ¬possible s21 := by
  apply cut 15 0x38e37283388cde60e30a230e0e220e200a80a88a2220280 _ [] (by decide +kernel)
  simp

end Seed257Only17
