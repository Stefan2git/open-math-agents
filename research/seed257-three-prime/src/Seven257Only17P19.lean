import Seven257StopQuad
/-! Adaptive certificate for the residual with 17 included and 19 absent. -/
namespace Seed257Only17
open CapacityStopQuad (possible cut)
open CapacityFrontier (S)
def s19 : S := (824,[17,157,487,823],26)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h19 : ¬possible s19 := by
  apply cut 14 0x3988e328383320e832822880e2220a21a4e0 _ [] (by decide +kernel)
  simp

end Seed257Only17
