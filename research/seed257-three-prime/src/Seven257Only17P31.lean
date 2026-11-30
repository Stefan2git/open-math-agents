import Seven257StopQuad
/-! Adaptive certificate for the residual with 17 included and 19 absent. -/
namespace Seed257Only17
open CapacityStopQuad (possible cut)
open CapacityFrontier (S)
def s31 : S := (131072,[17,823,8191,15607,80263],53)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem h31 : ¬possible s31 := by
  apply cut 11 0x28e80a93a6802c0a228f29802e028e22380c0a288e2228830282a88080 _ [] (by decide +kernel)
  simp

end Seed257Only17
